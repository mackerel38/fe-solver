//! 1 問を解く入口。結果は検証核の結論から作る。

use crate::engine::Engine;
use crate::search::{find_arb_candidates, find_candidates, find_pw_candidates, find_qsplit_candidates, Searcher};
use fe_kernel::{AddFamily, ArbFamily, Fact, Family, Kernel, Poly, PwFamily, QsFamily, Rel, ROOT};
use std::time::{Duration, Instant};

pub struct SolveOutput {
    pub kernel: Kernel,
    /// complete: 解の集合を決定（多項式・区分的な族）
    /// special: 解の集合を決定（加法的関数を含む族があり、病的な解をもつ）
    /// special_exist: 任意の加法的関数を含む族、または任意の区間をもつ族が解であることを示した（病的な解が存在する）が、
    /// 解の集合は未確定
    /// partial: 解を見つけたが未確定 / unresolved: 解も見つからない
    pub status: &'static str,
    pub families: Vec<Family>,
    pub found: Vec<Family>,
    pub pw_families: Vec<PwFamily>,
    pub pw_found: Vec<PwFamily>,
    /// 解の集合に含まれる加法的な族（special のとき）
    pub add_families: Vec<AddFamily>,
    /// 検証核で確かめた「任意の加法的関数を含む解の族」（根の方程式についての検証。special / special_exist）
    pub add_found: Option<AddFamily>,
    /// 検証核で確かめた「開区間または対数基底上に自由度のある解の族」（special_exist）
    pub arb_found: Option<ArbFamily>,
    /// 検証核で確かめた「有理数と無理数で式を変える解の族」（special_exist）
    pub qs_found: Option<QsFamily>,
    /// 独立の実代数的数・超越数の族。存在専用。
    pub alg_found: Option<QsFamily>,
    pub reasons: Vec<String>,
    pub error: Option<String>,
    pub elapsed: Duration,
    pub stats: Vec<(String, u64)>,
    /// 根で証明済みの主な事実（部分結果・未解決の報告用）
    pub root_facts: Vec<Fact>,
}

/// 探索の予定: (幅, 時間の割合) の列。各試行は新しい検証核で独立に行い、完全解決した時点で終える。
pub fn default_schedule() -> Vec<(f64, f64)> {
    match std::env::var("FE_SCHEDULE").ok().filter(|s| !s.trim().is_empty()).ok_or(()) {
        Ok(s) => s
            .split(',')
            .filter_map(|t| {
                let (w, f) = t.split_once(':')?;
                Some((w.parse().ok()?, f.parse().ok()?))
            })
            .collect(),
        // 既定: 幅 0.5 で時間の 25%、幅 1 で 35%、幅 2 で残り（20 秒/問の比較で 253 → 256）
        Err(_) => vec![(0.5, 0.25), (1.0, 0.35), (2.0, 1.0)],
    }
}

pub fn solve(lhs: Poly, rhs: Poly, timeout: Duration) -> Result<SolveOutput, String> {
    solve_with(lhs, rhs, timeout, &default_schedule())
}

/// 予定に従って幅を変えながら解く（反復拡幅）。最後の試行は残り時間をすべて使う。
pub fn solve_with(lhs: Poly, rhs: Poly, timeout: Duration, schedule: &[(f64, f64)]) -> Result<SolveOutput, String> {
    let start = Instant::now();
    let sched: Vec<(f64, f64)> = if schedule.is_empty() { vec![(1.0, 1.0)] } else { schedule.to_vec() };
    let mut last: Option<SolveOutput> = None;
    let mut w_last = 1.0;
    for (i, (w, frac)) in sched.iter().enumerate() {
        let remain = (start + timeout).saturating_duration_since(Instant::now());
        if remain.is_zero() && last.is_some() {
            break;
        }
        let t = if i + 1 == sched.len() { remain } else { timeout.mul_f64(*frac).min(remain) };
        let mut out = solve_once(lhs.clone(), rhs.clone(), t, *w)?;
        out.elapsed = start.elapsed();
        out.stats.push(("width_tried".into(), (*w * 100.0) as u64));
        if out.is_settled() {
            return Ok(out);
        }
        w_last = *w;
        last = Some(out);
    }
    // 予定を終えても時間が残っていれば（探索が手詰まりで早く終わった場合）、幅を倍にして残り時間で続ける
    // 幅の上限は既定 16（環境変数 FE_MAX_WIDTH で変更できる）
    let max_w: f64 = std::env::var("FE_MAX_WIDTH").ok().and_then(|v| v.parse().ok()).unwrap_or(16.0);
    let mut w = w_last;
    loop {
        let remain = (start + timeout).saturating_duration_since(Instant::now());
        if remain < Duration::from_secs(2) || remain < timeout / 10 || w >= max_w {
            break;
        }
        w *= 2.0;
        let mut out = solve_once(lhs.clone(), rhs.clone(), remain, w)?;
        out.elapsed = start.elapsed();
        out.stats.push(("width_tried".into(), (w * 100.0) as u64));
        if out.is_settled() {
            return Ok(out);
        }
        last = Some(out);
    }
    Ok(last.unwrap())
}

fn solve_once(lhs: Poly, rhs: Poly, timeout: Duration, width: f64) -> Result<SolveOutput, String> {
    let start = Instant::now();
    let k = Kernel::new(lhs, rhs)?;
    let mut engine = Engine::new(k, start + timeout);
    {
        let ax = engine.k.axiom();
        let sz = crate::order::poly_size(engine.k.clause(ax).lits()[0].poly());
        engine.size_cap = (2 * sz).max(60);
    }
    let mut s = Searcher::new(engine);
    s.width = width;
    let mut error = None;
    if let Err(m) = s.solve_root() {
        error = Some(m);
    }
    if error.is_none() {
        if let Err(m) = s.retry_timeouts(start + timeout) {
            error = Some(m);
        }
    }
    let concl = s.e.k.conclude();
    let mut found = find_candidates(&s.e.k);
    for fam in &concl.families {
        if !found.iter().any(|f| f.template() == fam.template()) {
            found.push(fam.clone());
        }
    }
    let mut pw_found = find_pw_candidates(&s.e.k);
    for fam in &concl.pw_families {
        if !pw_found.iter().any(|f| f.pieces() == fam.pieces() && f.breaks() == fam.breaks()) {
            pw_found.push(fam.clone());
        }
    }
    let mut add_found = s.additive_family();
    let mut arb_found = find_arb_candidates(&s.e.k);
    let qs_found = find_qsplit_candidates(&s.e.k, &found);
    // 存在専用。従来の証明を優先し、全解の葉を閉じる処理には渡さない。
    if add_found.is_none() && arb_found.is_none() && qs_found.is_none() {
        'search: for a in [0, 1, -1] {
            for b in [1, -1, 2, -2] {
                for c in [1, 0, -1] {
                    let kind = fe_kernel::AddKind::RankOne { a, b, c };
                    if let Ok(fam) = s.e.k.verify_additive_kind(&Poly::zero(), kind) {
                        if concl.complete && concl.add_families.is_empty() {
                            error = Some("健全性の警告: 非線形な加法的解と完全解決が衝突".into());
                        }
                        add_found = Some(fam);
                        break 'search;
                    }
                }
            }
        }
    }
    // 既存の族を優先。対数空間での任意性による存在証明は全解の葉には使わない。
    if add_found.is_none() && arb_found.is_none() && qs_found.is_none() {
        use fe_kernel::{ArbPiece,poly::qf};
        'try_log: for (n,d) in [(1,1),(-1,1),(2,1),(1,2),(-2,1),(-1,2),(3,1),(1,3)] {
            for projection in [false,true] {
                for bound in [1,2,7,127] {
                    let piece = ArbPiece::LogMap {scale:qf(n,d),bound,projection};
                    if let Ok(fam) = s.e.k.verify_arbitrary(vec![],vec![piece]) {
                        arb_found = Some(fam);
                        *s.stats.entry("log_map".into()).or_default() += 1;
                        break 'try_log;
                    }
                }
            }
        }
    }
    let mut alg_found=None;
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() {
        use fe_kernel::{ArbPiece::{Choice,Fixed},poly::qf};
        let x=Poly::var(0);
        let mut polys=vec![x.clone(),Poly::zero(),x.neg()];
        for family in &found {
            if family.params().is_empty() && !polys.contains(family.template()) {
                polys.push(family.template().clone());
            }
        }
        'alg: for a in &polys {
            for b in &polys {
                if a!=b {
                    if let Ok(fam)=s.e.k.verify_algebraic_split(a.clone(),b.clone()) {
                        alg_found=Some(fam);
                        *s.stats.entry("algebraic_split".into()).or_default()+=1;
                        break 'alg;
                    }
                }
            }
        }
        if alg_found.is_none() {
            // Perturb verified global solutions on a bounded open interval.
            'bands: for f in &found {
                let g=f.template();
                if !f.params().is_empty() || g.is_zero() {continue;}
                for n in [8,64] {
                    for (l,h) in [(-2,-1),(1,2)] {
                        let mut pcs=vec![Fixed(g.clone());5];
                        pcs[2]=Choice(g.clone(),g.neg());
                        if let Ok(fam)=s.e.k.verify_arbitrary(vec![qf(l,n),qf(h,n)],pcs) {
                            arb_found=Some(fam);
                            *s.stats.entry("bounded_choice".into()).or_default()+=1;
                            break 'bands;
                        }
                    }
                }
            }
        }
    }
    // Existence only: all previous constructions and exact classifications take priority.
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() && alg_found.is_none() {
        use fe_kernel::{ArbPiece,poly::qf};
        'field: for residual in [false,true] {
            for denom in 1..=4 {
                for num in [1,-1,2,-2,3,-3,4,-4] {
                    if (2..=denom).any(|v| num%v==0 && denom%v==0) {continue;}
                    let piece=ArbPiece::FieldMap {scale:qf(num,denom),residual};
                    if let Ok(fam)=s.e.k.verify_arbitrary(vec![],vec![piece]) {
                        arb_found=Some(fam);
                        *s.stats.entry(if residual {"field_residual"} else {"field_projection"}.into()).or_default()+=1;
                        break 'field;
                    }
                }
            }
        }
    }
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() && alg_found.is_none() {
        // Colour reversal at zero is not assumed. Try both orientations.
        let rows=[[1,-1],[1,0],[1,1],[-1,1],[0,1],[0,0],[-1,-1],[1,-2],[-2,1],[0,2],[0,-1],[-1,0]];
        'cone: for [a,b] in rows {
            for [c,d] in rows {
                let piece=fe_kernel::ArbPiece::LogCone([a,b,c,d]);
                if let Ok(fam)=s.e.k.verify_arbitrary(vec![],vec![piece]){
                    arb_found=Some(fam);
                    *s.stats.entry("log_cone".into()).or_default()+=1;
                    break 'cone;
                }
            }
        }
    }
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() && alg_found.is_none() {
        // Two affine maps, divided at either the valuation ring or
        // its maximal ideal. The verifier does not assume their validity.
        let mut choices = Vec::new();
        for m in [0,1,-1,2,-2] {
            for n in [0,1,-1,2,-2] {
                for h in [0,1,-1] {
                    for k in [0,1,-1] {
                        let (a,b)=((m,h),(n,k));
                        if a!=b {
                            choices.extend([[a,b,b],[a,a,b],[a,b,a]]);
                        }
                    }
                }
            }
        }
        for row in choices {
            let piece = fe_kernel::ArbPiece::Valuation(row);
            if let Ok(fam)=s.e.k.verify_arbitrary(vec![],vec![piece]) {
                arb_found = Some(fam);
                *s.stats.entry("valuation".into()).or_default()+=1;
                break;
            }
        }
    }
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() && alg_found.is_none() {
        // Try translated coordinates and an affine trend only after existing certificates.
        'lift: for c in [0,1,-1] {
            for m in [0,1,-1,2,-2] {
                for h in [0,1,-1] {
                    if (m,h,c)==(0,0,0) {continue;}
                    for s0 in [1,-1,2,-2] {
                        for residual in [false,true] {
                            let piece=fe_kernel::ArbPiece::FieldLift{m,h,c,s:s0,residual};
                            if let Ok(fam)=s.e.k.verify_arbitrary(vec![],vec![piece]) {
                                arb_found=Some(fam);
                                *s.stats.entry("field_lift".into()).or_default()+=1;
                                break 'lift;
                            }
                        }
                    }
                }
            }
        }
    }
    if !concl.complete && add_found.is_none() && arb_found.is_none() && qs_found.is_none() && alg_found.is_none() {
        // Separate the real sign from the valuation sign. Use two rows
        // and also try an independent third row in the homogeneous case.
        let mut rows:Vec<[i8;3]>=vec![];
        for b in [0,1,-1] {
            for p in [0,1,-1] {
                for n in [0,1,-1] {rows.push([p,n,b]);}
            }
            for p in [2,3,5,-2,-3,-5] {rows.push([p,-p,b]);}
        }
        'signed: for &a in &rows {
            for &b in &rows {
                if a==b || a[0]==a[1] && b[0]==b[1] {continue;}
                if (a[0].abs()>1 || b[0].abs()>1) && (a[0]!=-b[0] || a[2]!=b[2]) {continue;}
                for &c in &rows {
                    if c!=a && c!=b && (a[2]!=0 || b[2]!=0 || c[2]!=0 || c[0].abs()>1) {continue;}
                    let piece=fe_kernel::ArbPiece::SignedLayer([a,b,c]);
                    if let Ok(fam)=s.e.k.verify_arbitrary(vec![],vec![piece]) {
                        arb_found=Some(fam);
                        *s.stats.entry("signed_layer".into()).or_default()+=1;
                        break 'signed;
                    }
                }
            }
        }
    }
    // 健全性の確認: 解の集合を決めた（complete / special）のに、任意の区間をもつ族（無数の、区分的な式で書けない解を含む）が
    // 解なら矛盾。そのときは内部エラーとして報告する（起きてはならない）。有理数と無理数で式を変える族も同じ
    // （多項式・区分的な式で書けず、加法的関数 + 多項式の形でもない）
    if concl.complete && error.is_none() && arb_found.is_some() {
        error = Some("健全性の警告: 解の集合を決めたが、任意の区間をもつ族も解である".into());
    }
    if concl.complete && error.is_none() && qs_found.is_some() {
        error = Some("健全性の警告: 解の集合を決めたが、有理数と無理数で式を変える族も解である".into());
    }
    let status = if concl.complete && error.is_none() {
        if concl.add_families.is_empty() {
            "complete"
        } else {
            "special"
        }
    } else if add_found.is_some() || arb_found.is_some() || qs_found.is_some() || alg_found.is_some() {
        "special_exist"
    } else if !found.is_empty() || !pw_found.is_empty() {
        "partial"
    } else {
        "unresolved"
    };
    let mut reasons: Vec<String> = s.open.iter().map(|(b, r)| format!("枝{}: {}", b.0, r)).collect();
    if s.e.mem_exceeded.get() {
        reasons.insert(0, format!("{}（{} MB）に達したので探索を打ち切った", crate::engine::MEMORY_LIMIT, crate::engine::max_mb()));
    }
    if let Some(e) = &error {
        reasons.push(format!("内部エラー: {}", e));
    }
    if !concl.complete && reasons.is_empty() {
        reasons.push("未解決の枝がある".into());
    }
    // 根の単位等式で小さいもの
    let mut root_facts: Vec<Fact> = Vec::new();
    for i in 0..s.e.k.num_facts() {
        let f = s.e.k.fact_at(i).unwrap();
        let rec = s.e.k.fact(f);
        if rec.branch() != ROOT {
            continue;
        }
        let c = rec.clause();
        if c.lits().len() == 1 && c.lits()[0].rel() == Rel::Eq && !c.is_tautology() {
            root_facts.push(f);
        }
    }
    root_facts.sort_by_key(|f| crate::order::poly_size(s.e.k.clause(*f).lits()[0].poly()));
    let mut seen = std::collections::HashSet::new();
    root_facts.retain(|f| seen.insert(s.e.k.clause(*f).clone()));
    root_facts.truncate(12);
    root_facts.sort();
    Ok(SolveOutput {
        status,
        families: concl.families.clone(),
        found,
        pw_families: concl.pw_families.clone(),
        pw_found,
        add_families: concl.add_families.clone(),
        add_found,
        arb_found,
        qs_found,
        alg_found,
        reasons,
        error,
        elapsed: start.elapsed(),
        stats: s.stats.clone().into_iter().chain(s.e.timing.iter().map(|(k, v)| (format!("us_{}", k), *v as u64))).collect(),
        root_facts,
        kernel: s.e.k,
    })
}

impl SolveOutput {
    /// 解の集合を決定したか（complete か special）
    pub fn is_settled(&self) -> bool {
        self.status == "complete" || self.status == "special"
    }
}

/// 人間向けの報告（証明文は fe_render が検証核の記録から生成する）
pub fn report(out: &SolveOutput) -> String {
    let k = &out.kernel;
    let concl = k.conclude();
    let mut s = String::new();
    match out.status {
        "complete" => {
            s.push_str("状態: 完全解決\n");
            s.push_str(&fe_render::render(k, &concl));
        }
        "special" => {
            s.push_str("状態: 特殊解決\n");
            s.push_str(&fe_render::render(k, &concl));
        }
        _ => {
            s.push_str(match out.status {
                "special_exist" => "状態: 特殊解決\n",
                "partial" => "状態: 部分結果\n",
                _ => "状態: 未解決\n",
            });
            s.push_str(&format!("方程式: {}\n", fe_render::fmt_equation(k)));
            if let Some(fam) = &out.add_found {
                s.push_str(&fe_render::render_additive_exist(k, fam));
            } else if let Some(fam) = &out.arb_found {
                s.push_str(&fe_render::render_arb_exist(k, fam));
            } else if let Some(fam) = out.qs_found.as_ref().or(out.alg_found.as_ref()) {
                s.push_str(&fe_render::render_qsplit_exist(k, fam));
            }
            // 病的な解の族（上の【病的な解の存在】）に含まれるものは省く
            let in_add = |f: &Family| out.add_found.iter().any(|a| fe_render::subsumed_by_additive(f, a));
            let in_arb = |f: &Family| out.add_found.is_none() && out.arb_found.iter().any(|a| fe_render::family_in_arb(f, a));
            let pw_in_arb = |f: &PwFamily| out.add_found.is_none() && out.arb_found.iter().any(|a| fe_render::pw_in_arb(f, a));
            let fams: Vec<&Family> = fe_render::display_families(&out.found).into_iter().filter(|f| !in_add(f) && !in_arb(f)).collect();
            let pws: Vec<&PwFamily> = out.pw_found.iter().filter(|f| !pw_in_arb(f)).collect();
            if !fams.is_empty() || !pws.is_empty() {
                s.push_str("見つけた解:\n");
                for f in fams {
                    s.push_str(&format!("  {}\n", fe_render::fmt_family(f)));
                }
                for f in pws {
                    s.push_str(&format!("  {}\n", fe_render::fmt_pw(f)));
                }
            }
            // 止まった理由（内部の枝番号は外し、同じ理由はまとめる）
            s.push_str("止まった理由:\n");
            let mut why: Vec<(String, usize)> = Vec::new();
            for r in &out.reasons {
                let t = match r.split_once(": ") {
                    Some((head, rest)) if head.starts_with('枝') => rest.to_string(),
                    _ => r.clone(),
                };
                match why.iter_mut().find(|(w, _)| *w == t) {
                    Some((_, n)) => *n += 1,
                    None => why.push((t, 1)),
                }
            }
            for (w, n) in why {
                if n > 1 {
                    s.push_str(&format!("  {}（{} つの場合）\n", w, n));
                } else {
                    s.push_str(&format!("  {}\n", w));
                }
            }
            s.push_str("証明済みの事実:\n");
            s.push_str(&fe_render::render_facts(k, &out.root_facts));
        }
    }
    s
}
