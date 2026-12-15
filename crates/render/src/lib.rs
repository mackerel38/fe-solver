//! fe_render: 検証核が記録した導出から、日本語の証明文を機械的に生成する。
//!
//! 入力は `fe_kernel::Kernel`（読み取り専用）だけで、探索部からの文章は一切受け取らない。
//! 証明に必要な事実は、結論（各葉の矛盾・解の確定・場合分けに使った事実）から前提をたどって集める。
#![forbid(unsafe_code)]

use fe_kernel::kernel::{Conclusion, Split};
use fe_kernel::poly::Q;
use fe_kernel::{Atom, BranchId, Clause, Fact, Kernel, Lit, Mono, Poly, Rel, Rule, ROOT};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// ---------------------------------------------------------------------------
// 式の表示

/// 変数名（節ごとに x, y, z, …）
pub fn var_name(i: u32) -> String {
    const N: [&str; 6] = ["x", "y", "z", "w", "u", "v"];
    if (i as usize) < N.len() {
        N[i as usize].to_string()
    } else {
        format!("x{}", i)
    }
}

/// 検証核が導入した定数の名前（c はパラメータ用に空けておく）
pub fn const_name(i: u32) -> String {
    const N: [&str; 12] = ["a", "b", "d", "e", "g", "h", "k", "m", "n", "p", "q", "r"];
    if (i as usize) < N.len() {
        N[i as usize].to_string()
    } else {
        format!("a{}", i)
    }
}

fn fmt_q(c: &Q) -> String {
    if c.is_integer() {
        format!("{}", c.numer())
    } else {
        format!("{}/{}", c.numer(), c.denom())
    }
}

/// f の入れ子の深さ（表示順と左辺の選択に使う）
fn atom_depth(a: &Atom) -> u32 {
    match a {
        Atom::Var(_) | Atom::Const(_) => 0,
        Atom::F(p) | Atom::Inv(p) => 1 + poly_depth(p),
    }
}
fn poly_depth(p: &Poly) -> u32 {
    p.terms().iter().flat_map(|(m, _)| m.factors().iter().map(|(a, _)| atom_depth(a))).max().unwrap_or(0)
}
fn atom_size(a: &Atom) -> u32 {
    match a {
        Atom::Var(_) | Atom::Const(_) => 1,
        Atom::F(p) | Atom::Inv(p) => 1 + p.terms().iter().map(|(m, _)| 1 + m.factors().iter().map(|(b, e)| atom_size(b) * e).sum::<u32>()).sum::<u32>(),
    }
}
fn mono_key(m: &Mono) -> (u32, u32, u32, u32) {
    let fcount = m.factors().iter().filter(|(a, _)| matches!(a, Atom::F(_))).map(|(_, e)| *e).sum();
    let depth = m.factors().iter().map(|(a, _)| atom_depth(a)).max().unwrap_or(0);
    let size = m.factors().iter().map(|(a, e)| atom_size(a) * e).sum();
    (depth, fcount, size, m.degree())
}

pub struct Names<'a> {
    pub param: Option<&'a dyn Fn(&Atom) -> Option<String>>,
}

impl<'a> Names<'a> {
    pub fn plain() -> Names<'static> {
        Names { param: None }
    }
}

fn fmt_atom(a: &Atom, n: &Names) -> String {
    if let Some(pf) = n.param {
        if let Some(s) = pf(a) {
            return s;
        }
    }
    match a {
        Atom::Var(i) => var_name(*i),
        Atom::Const(i) => const_name(*i),
        Atom::F(p) => format!("f({})", fmt_poly(p, n)),
        Atom::Inv(p) => {
            let s = fmt_poly(p, n);
            // 中身が変数・定数 1 つのときだけ括弧を省く（1/xy・1/1/x のような紛らわしい表示を避ける）
            let simple = p.terms().len() == 1
                && p.terms()[0].1.is_one()
                && matches!(p.terms()[0].0.factors(), [(Atom::Var(_) | Atom::Const(_), 1)]);
            if simple {
                format!("1/{}", s)
            } else {
                format!("1/({})", s)
            }
        }
    }
}

fn fmt_mono(m: &Mono, n: &Names) -> String {
    // 変数・定数を先に、f(...) を後に（xf(y) のような慣習的な表記）
    let mut parts: Vec<(i32, String)> = Vec::new();
    for (a, e) in m.factors() {
        let is_param = n.param.map_or(false, |pf| pf(a).is_some());
        let s = fmt_atom(a, n);
        let s = if *e == 1 { s } else { format!("{}^{}", s, e) };
        let key = match a {
            _ if is_param => -1,
            Atom::Var(_) => 0,
            Atom::Const(_) => 1,
            Atom::Inv(_) => 2,
            Atom::F(_) => 3,
        };
        parts.push((key, s));
    }
    parts.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = String::new();
    let mut prev_alpha = false;
    let mut prev_inv = false;
    for (_, s) in parts {
        // 1文字の名前どうしが続くとき（x y → xy）以外で曖昧になりそうなら · を入れる（1/x の後ろも）
        let starts_digit = s.chars().next().map_or(false, |c| c.is_ascii_digit());
        if !out.is_empty() && (starts_digit || prev_inv || (prev_alpha && s.starts_with("1/"))) {
            out.push('·');
        }
        prev_alpha = true;
        prev_inv = s.starts_with("1/");
        out.push_str(&s);
    }
    out
}

/// 項を複雑さの降順に並べて表示する
pub fn fmt_poly(p: &Poly, n: &Names) -> String {
    if p.is_zero() {
        return "0".into();
    }
    let mut terms: Vec<&(Mono, Q)> = p.terms().iter().collect();
    terms.sort_by(|a, b| mono_key(&b.0).cmp(&mono_key(&a.0)).then_with(|| a.0.cmp(&b.0)));
    let mut out = String::new();
    for (i, (m, c)) in terms.iter().enumerate() {
        let neg = c.is_negative();
        let a = c.abs();
        if i == 0 {
            if neg {
                out.push('-');
            }
        } else {
            out.push_str(if neg { " - " } else { " + " });
        }
        if m.is_one() {
            out.push_str(&fmt_q(&a));
        } else if a.is_one() {
            out.push_str(&fmt_mono(m, n));
        } else if a.is_integer() {
            out.push_str(&format!("{}{}", fmt_q(&a), fmt_mono(m, n)));
        } else {
            out.push_str(&format!("({}){}", fmt_q(&a), fmt_mono(m, n)));
        }
    }
    out
}

fn wrap(s: String, p: &Poly) -> String {
    if p.terms().len() > 1 {
        format!("({})", s)
    } else {
        s
    }
}

/// リテラルを「左辺 関係 右辺」の形で表示する。f を含む項を左辺に集める。
pub fn fmt_lit(l: &Lit, n: &Names) -> String {
    let p = l.poly();
    let has_f = |m: &Mono| m.factors().iter().any(|(a, _)| matches!(a, Atom::F(_)));
    let mut left: Vec<(Mono, Q)> = Vec::new();
    let mut right: Vec<(Mono, Q)> = Vec::new();
    let any_f = p.terms().iter().any(|(m, _)| has_f(m));
    if any_f {
        for (m, c) in p.terms() {
            if has_f(m) {
                left.push((m.clone(), c.clone()))
            } else {
                right.push((m.clone(), -c.clone()))
            }
        }
    } else {
        // f を含まない: 最も次数の高い項を左辺に
        let mut ts: Vec<(Mono, Q)> = p.terms().to_vec();
        ts.sort_by(|a, b| mono_key(&b.0).cmp(&mono_key(&a.0)).then_with(|| a.0.cmp(&b.0)));
        let mut it = ts.into_iter();
        if let Some(t) = it.next() {
            left.push(t);
        }
        for (m, c) in it {
            right.push((m, -c));
        }
    }
    let mut lp = Poly::from_terms(left);
    let mut rp = Poly::from_terms(right);
    let rel = l.rel();
    // 左辺の主項の係数が負なら両辺に −1 を掛ける（不等号は向きが変わる）
    let lead_neg = {
        let mut ts: Vec<&(Mono, Q)> = lp.terms().iter().collect();
        ts.sort_by(|a, b| mono_key(&b.0).cmp(&mono_key(&a.0)).then_with(|| a.0.cmp(&b.0)));
        ts.first().map_or(false, |(_, c)| c.is_negative())
    };
    let mut flipped = false;
    if lead_neg {
        lp = lp.neg();
        rp = rp.neg();
        flipped = true;
    }
    let rs = match (rel, flipped) {
        (Rel::Eq, _) => "=",
        (Rel::Ne, _) => "≠",
        (Rel::Gt, false) => ">",
        (Rel::Gt, true) => "<",
        (Rel::Ge, false) => "≥",
        (Rel::Ge, true) => "≤",
    };
    format!("{} {} {}", fmt_poly(&lp, n), rs, fmt_poly(&rp, n))
}

fn lit_has_f(l: &Lit) -> bool {
    l.poly().has_f()
}

/// 節を日本語で表示する
pub fn fmt_clause(c: &Clause, n: &Names) -> String {
    if c.is_false() {
        return "矛盾".into();
    }
    let used: BTreeSet<u32> = c.lits().iter().flat_map(|l| l.poly().vars()).collect();
    let quant = if used.is_empty() {
        String::new()
    } else {
        let vs: Vec<String> = used.iter().map(|&i| var_name(i)).collect();
        format!("任意の実数 {} について ", vs.join(", "))
    };
    let conds: Vec<&Lit> = c.lits().iter().filter(|l| !lit_has_f(l) && l.poly().has_var()).collect();
    let mains: Vec<&Lit> = c.lits().iter().filter(|l| lit_has_f(l) || !l.poly().has_var()).collect();
    let body = if !conds.is_empty() && !mains.is_empty() {
        let cs: Vec<String> = conds.iter().map(|l| fmt_lit(&l.negate(), n)).collect();
        let ms: Vec<String> = mains.iter().map(|l| fmt_lit(l, n)).collect();
        format!("{} ならば {}", cs.join(" かつ "), ms.join(" または "))
    } else {
        let ls: Vec<String> = c.lits().iter().map(|l| fmt_lit(l, n)).collect();
        ls.join(" または ")
    };
    format!("{}{}", quant, body)
}

// ---------------------------------------------------------------------------
// 依存関係

fn premises(r: &Rule) -> Vec<Fact> {
    match r {
        Rule::Axiom | Rule::Hypothesis { .. } | Rule::Trichotomy { .. } | Rule::InvAxiom { .. } | Rule::EqOrNe { .. } => {
            vec![]
        }
        Rule::Congruence { items, .. } => items.iter().map(|(_, f, _)| *f).collect(),
        Rule::Instantiate { premise, .. }
        | Rule::ZeroProduct { premise, .. }
        | Rule::NonzeroFactor { premise, .. }
        | Rule::StrictNe { premise, .. }
        | Rule::SquareRange { premise, .. }
        | Rule::Weaken { premise, .. } => vec![*premise],
        Rule::LinComb { items } => items.iter().map(|(_, f, _)| *f).collect(),
        Rule::Resolve { a, b, .. } | Rule::MulIneq { a, b, .. } => vec![*a, *b],
        Rule::PosComb { ineqs, eqs, .. } => {
            ineqs.iter().map(|(_, f, _)| *f).chain(eqs.iter().map(|(_, f, _)| *f)).collect()
        }
        Rule::Merge { facts, .. } => facts.iter().flatten().copied().collect(),
        Rule::CauchyBounded { additive, bound } => vec![*additive, *bound],
        Rule::MixedShift{premise,witness} => vec![*premise,witness[0],witness[1]],
        Rule::GraphTranspose{premise}|Rule::SquareSupport{premise}|Rule::PolarShift{premise}|Rule::ReciprocalScale{premise}|Rule::SupportAction{premise,..}|Rule::RayComposition{premise,..} => vec![*premise],
        Rule::SignedRay{premise,sign} => vec![*premise,*sign],
        Rule::AffineTransport{premise} => vec![*premise],
        Rule::AffineXY { premise } | Rule::AffineFF { premise }
            | Rule::AffineSquareShift { premise } | Rule::AffineGraph { premise }
            | Rule::AffineDilation { premise } | Rule::AffinePunctured { premise } | Rule::LinearTail { premise } | Rule::AffineCofinite { premise }
            | Rule::AffineImage { premise }
            | Rule::LinearScale { premise }
            | Rule::LinearRay { premise }
            | Rule::AffineProduct { premise } | Rule::AffineOrbit { premise } => vec![*premise],
        Rule::AdditiveSquare { add, sq } => vec![*add, *sq],
        Rule::ImportLemma { premise, .. } => vec![*premise],
    }
}

/// 結論に必要な事実をすべて集める
fn needed_facts(k: &Kernel, roots: &[Fact]) -> BTreeSet<Fact> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<Fact> = roots.to_vec();
    while let Some(f) = stack.pop() {
        if !seen.insert(f) {
            continue;
        }
        for p in premises(k.fact(f).rule()) {
            stack.push(p);
        }
    }
    seen
}

/// 証明木で「意味のある」枝（閉じた葉・解の葉・その祖先）から、根となる事実を集める
fn proof_roots(k: &Kernel, b: BranchId, out: &mut Vec<Fact>) {
    let r = k.branch(b);
    if let Some(f) = r.contradiction() {
        out.push(f);
        return;
    }
    if let Some((f, _)) = r.solution() {
        out.push(*f);
    }
    if let Some((fs, _)) = r.pw_solution() {
        out.extend(fs.iter().copied());
    }
    if let Some((fs, _)) = r.add_solution() {
        out.extend(fs.iter().copied());
    }
    if let Some(Split::Components { fact }) = r.split() {
        out.push(*fact);
    }
    for &c in r.children() {
        proof_roots(k, c, out);
    }
}

// ---------------------------------------------------------------------------
// 規則ごとの文

struct Ctx<'a> {
    k: &'a Kernel,
    label: BTreeMap<Fact, usize>,
    next: usize,
    out: String,
}

impl<'a> Ctx<'a> {
    fn lbl(&self, f: Fact) -> String {
        match self.label.get(&f) {
            Some(i) => format!("({})", i),
            None => format!("(#{})", f.index()),
        }
    }
    fn subst_str(&self, prem: &Clause, subst: &[Poly], is_axiom: bool) -> String {
        let n = Names::plain();
        if is_axiom {
            let args: Vec<String> = subst.iter().map(|t| fmt_poly(t, &n)).collect();
            return format!("P({})", args.join(", "));
        }
        let used: BTreeSet<u32> = prem.lits().iter().flat_map(|l| l.poly().vars()).collect();
        let mut parts = Vec::new();
        for (i, t) in subst.iter().enumerate() {
            if i as u32 >= prem.nvars() {
                break;
            }
            if *t == Poly::var(i as u32) || !used.contains(&(i as u32)) {
                continue;
            }
            parts.push(format!("{} → {}", var_name(i as u32), fmt_poly(t, &n)));
        }
        if parts.is_empty() {
            "変数名をそのまま".into()
        } else {
            parts.join(", ")
        }
    }
    fn coef_str(&self, c: &Poly, first: bool) -> (bool, String) {
        let n = Names::plain();
        if let Some(q) = c.as_const() {
            let neg = q.is_negative();
            let a = q.abs();
            let s = if a.is_one() { String::new() } else { format!("{}·", fmt_q(&a)) };
            let _ = first;
            return (neg, s);
        }
        // 多項式係数: 主項の符号で向きを決める
        let lead_neg = c.leading_coeff().map_or(false, |q| q.is_negative());
        let cc = if lead_neg { c.neg() } else { c.clone() };
        (lead_neg, format!("{}·", wrap(fmt_poly(&cc, &n), &cc)))
    }
    fn reason(&self, f: Fact) -> String {
        let k = self.k;
        let rec = k.fact(f);
        let n = Names::plain();
        match rec.rule() {
            Rule::Axiom => "与えられた方程式".into(),
            Rule::Hypothesis { .. } => "この場合の仮定".into(),
            Rule::Instantiate { premise, subst } => {
                let is_ax = *premise == k.axiom();
                if is_ax {
                    format!("{} より", self.subst_str(k.clause(*premise), subst, true))
                } else {
                    format!("{} で {} として", self.lbl(*premise), self.subst_str(k.clause(*premise), subst, false))
                }
            }
            Rule::LinComb { items } => {
                if items.len() == 1 {
                    let (c, p, _) = &items[0];
                    if c.as_const().map_or(false, |q| q.is_one()) {
                        return format!("{} を整理して", self.lbl(*p));
                    }
                }
                let mut s = String::new();
                for (i, (c, p, _)) in items.iter().enumerate() {
                    let (neg, cs) = self.coef_str(c, i == 0);
                    if i == 0 {
                        if neg {
                            s.push('−');
                        }
                    } else {
                        s.push_str(if neg { " − " } else { " + " });
                    }
                    s.push_str(&cs);
                    s.push_str(&self.lbl(*p));
                }
                format!("{} を計算して", s)
            }
            Rule::Congruence { base, items } => {
                let mut arg = base.clone();
                for (m, f, li) in items {
                    arg = arg.add(&m.mul(k.clause(*f).lits()[*li].poly()));
                }
                let fs: Vec<String> = items.iter().map(|(_, f, _)| self.lbl(*f)).collect();
                format!(
                    "{} より {} = {} なので、f の値も等しく",
                    fs.join(", "),
                    fmt_poly(&arg, &n),
                    fmt_poly(base, &n)
                )
            }
            Rule::EqOrNe { poly } => format!("{} は 0 か 0 でないかのどちらかなので", fmt_poly(poly, &n)),
            Rule::ZeroProduct { premise, factors, .. } => {
                let fs: Vec<String> = factors.iter().map(|q| format!("({})", fmt_poly(q, &n))).collect();
                format!("{} を {} = 0 と因数分解して", self.lbl(*premise), fs.join(""))
            }
            Rule::NonzeroFactor { premise, factors, .. } => {
                let fs: Vec<String> = factors.iter().map(|q| format!("({})", fmt_poly(q, &n))).collect();
                format!("{} より {} ≠ 0 なので", self.lbl(*premise), fs.join(""))
            }
            Rule::Resolve { a, la, b, .. } => {
                let l = &k.clause(*a).lits()[*la];
                { let _ = l; format!("{} と {} より", self.lbl(*a), self.lbl(*b)) }
            }
            Rule::Trichotomy { .. } => "実数の三分律より".into(),
            Rule::StrictNe { premise, .. } => format!("{} より", self.lbl(*premise)),
            Rule::PosComb { ineqs, eqs, squares, constant } => {
                let mut parts: Vec<String> = Vec::new();
                for (c, f, _) in ineqs {
                    parts.push(if c.is_one() { self.lbl(*f) } else { format!("{}·{}", fmt_q(c), self.lbl(*f)) });
                }
                for (c, f, _) in eqs {
                    let (neg, cs) = self.coef_str(c, false);
                    parts.push(format!("{}{}{}", if neg { "−" } else { "" }, cs, self.lbl(*f)));
                }
                for (c, s) in squares {
                    let sq = format!("({})^2", fmt_poly(s, &n));
                    parts.push(if c.is_one() { sq } else { format!("{}·{}", fmt_q(c), sq) });
                }
                if !constant.is_zero() {
                    parts.push(fmt_q(constant));
                }
                let base = "";
                format!("{} の和をとって{}", parts.join(" + "), base)
            }
            Rule::MulIneq { a, b, .. } => format!("{} と {} を掛け合わせて", self.lbl(*a), self.lbl(*b)),
            Rule::SquareRange { premise, var } => format!(
                "{} は {} を {}^2 の形でだけ含み、0 以上の任意の実数は平方数なので",
                self.lbl(*premise),
                var_name(*var),
                var_name(*var)
            ),
            Rule::InvAxiom { poly } => format!("{} ≠ 0 ならば逆数 {} が存在するので", fmt_poly(poly, &n), fmt_atom(&Atom::Inv(std::rc::Rc::new(poly.clone())), &n)),
            Rule::Weaken { premise, .. } => format!("{} より特に", self.lbl(*premise)),
            Rule::CauchyBounded { additive, bound } => format!(
                "{} より g(x) = f(x) − f(0) は加法的、{} より g は x ≥ 0 で片側に有界なので",
                self.lbl(*additive),
                self.lbl(*bound)
            ),
            Rule::MixedShift{premise,witness} => format!(
                "{} を f(P+Axf(x))=f(P)+Cxf(x) と書く。x≠0 で P は全実数を走る。傾き r=C/A の移動群 H は全ての Axf(x) を含み、{} と {} により非零。h∈H について x±h で差を取ると倍率環 M={{s:sH⊆H}} に 2A(f(x)+rx)、従って 4Ch が入る。2Cx と 2Af(x) の和と積は M に入り、全実数が M 上整かつ次数2以下。逆元の整方程式から M は体。真部分体なら平方完成で u>0, u∉M, u²∈M を得るが M(√u)=M(u) の共役で平方が負になる。よって M=H=ℝ なので",
                self.lbl(*premise),self.lbl(witness[0]),self.lbl(witness[1])),
            Rule::GraphTranspose{premise} => format!(
                "{} を g(W(x,y))=W(y,x), g=f/c, U(x)=x+g(x), W(x,y)=U(x)(ay+bf(y)+d)+py+qf(y)+r と書く。w=W(x,y) なら g(g(w))=w で U(w)=U(g(w))。従って W(w,t)=W(g(w),t) に g を作用させ (w−g(w))((a−bc)U(t)+p−qc)=0。a≠bc より U が定数か W が対称。後者も対称式の y=1 と 0 の差で f(x) の係数 a/c−b は非零なので",
                self.lbl(*premise)),
            Rule::SquareSupport{premise} => format!(
                "{} で z=f(0) とすると f(bz²)=0。y=bz² で f(ax²)=cxf(x)、従って奇関数。r=√(b/a) とすれば f(y)≠0 で cr f(rf(y))=dy、よって非零値について単射。零関数でなければ h=bf(y)², f(h)≠0 を選べ、t≥0 で f(t+h)=f(t)+f(h) なので零点は原点だけ。従って全射となり、全ての h≥0 で成り立つ加法性と奇性を得る。非零関数の場合は f(1)≠0 なので加法性と x=1 から a=c、x+1 で極化して線形。零関数なら自明なので",
                self.lbl(*premise)),
            Rule::SupportAction{premise,square:false} => format!(
                "{} を f(af(x)(x+y))=cxf(x)+df(x)f(y) と書く。z=f(0)≠0 と仮定すれば y=−x で z=cxf(x)+df(x)f(−x)、零点はなく ±x 比較で x≠0 なら f(−x)=−f(x)。すると y=0 で ±x の左辺が同じで右辺が異なる。ゆえに z=0。y=−x より f(x)≠0 なら f(−x)=−cx/d、再適用で f(x)=cx/d。零関数なら結論は自明。そうでなければ f(x)≠0 の x を固定すると、y=0 で a=d。任意の零点 y でも右辺は同じ非零値となり、非零値の原像は唯一なので y=0。よって",self.lbl(*premise)),
            Rule::SupportAction{premise,square:true} => format!(
                "{} を f(af(x)(x+y))=c f(bx²)+df(x)f(y)（a,b,c,d>0, 2a≠d）と書く。z=f(0), W=c f(bx²)=z−df(x)f(−x) と置く。定数関数なら既にアフィンである（定数値 q は q=cq+dq² を満たす）。以下は非定数とし、像 I は二点以上を含む。台 S={{x:f(x)≠0}} の各 x に対し X=af(x), D=df(x) と置く。横成分が全単射なので (t,u)↦(X(x+t),W(x)+Du) はグラフの自己同型であり、縦作用は I を I に全単射で写す。縦作用が非可換なら交換子で移動 (h,k), k≠0 を得る。横移動群 L は共役で X 倍に閉じる。f(x+nh)=f(x)+nk より像は無限なので T=af(t)≠0,1 を固定し、横交換差 (1−T)Xx−(1−X)Tt を x+nh で取る。例外は高々一つ、二次式の整数差分で全 n に延長できる。n=1 と 0 の差から x=0 時の差を引き、(1−T)(X−az)h を除くと (1−T)akx∈L、従って f−z は加法的。y=x,0 の比較で W=d(f(x)−z)²+z−dz²、半直線で下に有界な加法関数は線形。次に縦作用が可換とする。W≡0 なら z=0、S は負側にあり、x∈S なら y=x で 2Xx∈S より f(x)>0、横作用で S を保つため上限 U は固定され X=U/(U+x)。S が単集合なら X=1/2, df(x)=1 で 2a=d に反する。従って S には二点以上あり、1/f(y)=a(U+y)/U の傾きを 1/f(X(x+y))=1/(Df(y)) で比べ XD=1。すると X は正の定数となり X=U/(U+x) に反する。それ以外では台上に W≠0 がある（台外 W=z、z≠0 なら W(0)≠0）。全倍率1なら有限像で非零の移動は不可能。従って共通不動点 p≠0 があり W=p(1−df(x))（台上）。±x が台に入れば f(x)=f(−x) で二次式の根、片方だけなら W=z で値は一定。従って I は有限で、非定数の仮定から直径 Δ=max I−min I>0。I=W(x)+DI より Δ=|D|Δ、従って台上で D=±1。W≠0 の台上の点は倍率 −1。z≠0 なら dz=−1, W(0)=−2/d、0 が像に入れば −2/d も像に入り矛盾。入らなければ全点で f(x)=f(−x)、W は −2/d で定数ゆえ f も定数となり矛盾。z=0 なら W≠0 の点で ±x∈S、D=−1、W=−1/d。縦作用は 1/d を −2/d に写すので 1/d は像に入れず I={{0,−1/d}}。従って台上で常に D=−1, W=−1/d で S は原点対称。±x の横作用を比べて 2Xx は周期、共役で 2x も周期。横作用は台と補集合を交換するので、固定した x∈S に対し補集合の任意の点は X(x+y)（y∈S）と書け、2(x+y) が周期なので共役で 2X(x+y) も周期。全実数が周期となり非定数に反する。従って",self.lbl(*premise)),
            Rule::ReciprocalScale{premise} => format!(
                "{} を x の尺度を変えて f(Axf(y))=d(yf(x)+f(xy)), Ad≠0 と書く。x=0 より f(0)=0、零関数なら結論は自明。以下は非零関数とし y=1 より s=f(1)≠0。x=1 より単射。(xy,1/y) と比較し y≠0 で f(t f(y)/(y f(1/y)))=y f(t)。t=1 より比は全非零実数を走る（任意の u≠0 に y=f(u)/s を使い単射性）。従って M=f/s は乗法的。x=1 の式と M(As)=2d より M(M(y))=(y+M(y))/2。y の平方でも比較すれば (y−M(y))²=0 なので",self.lbl(*premise)),
            Rule::PolarShift{premise} => format!(
                "{} よりグラフの移動群は x≠0 で (af(x)²,cx²) を含み、縦成分は全実数。移動 (h,k) に対し x±nh で引き、十分大きい連続整数 n の差を取ると (4af(x)k,4cxh) も移動。従って横成分も全実数で F=f−f(0) は加法的かつ全射。aF(f(x)²)=cx² の正負比較で f(0)=0、極化で F(F(x)F(y))=(c/a)xy。単射性と y=1 の式から F/F(1) は実数体準同型で、順序を保ち有理数を固定するので",
                self.lbl(*premise)),
            Rule::RayComposition{premise,transport:false} => format!(
                "{} を g(Axg(x)+g(t))=Cx²+t (t≥0, g=bf) と書く。x=0 で g(g(t))=t、x=g(0),t=0 で g(0)=0。t=0 で x=s と g(s) を比べて g(s)²=s² (s≥0)。正の不動点が上に非有界なら C=A で、大きな不動点 x に対して g(t)=-t<0 は絶対値に矛盾。それ以外なら両端で g(t)=-t。いずれも t を大きくして",
                self.lbl(*premise)),
            Rule::RayComposition{premise,transport:true} => format!(
                "{} で z=f(0) とすると f(az²)=z。y=az²,0 を比べると z≠0 なら f は定数となり cx² に矛盾。ゆえに z=0。f(af(x)²)=cx² より非負域の像は非負域を含み、従って af(x)² は非負域全体を走るので非負域の像はちょうど非負域。x=1/k で正の遠方は一次式となり、平方の式で切片0、傾き m=k/b, c=am³。正の x に対し y を大きくして f(x)=mx、従って全域で |f(x)|=m|x|。負の x で y=-am²x/b とすれば負側も同じ直線となり",
                self.lbl(*premise)),
            Rule::SignedRay{premise,sign} => format!(
                "{} の積と平方を比較する。原点が零でなければ定数となるか、片側で定数となり平方項と矛盾。片方の変数を零にすると非負域の傾きが定まる。像の平方が引数のときは、上方半直線の全単射から単調性を得て、二回合成が四乗の定数倍になる写像の正の不動点で同じ結論を得る。負数の対で積を比較すると負側では同じ傾きかその逆符号に限り、{} より",
                self.lbl(*premise),self.lbl(*sign)),
            Rule::AffineTransport{premise} => format!(
                "{} で定数の場合を除く。像をその中に写すアフィン変換 t↦c f(x)+dxt が各非零倍率について存在する。倍率−1で平行移動を反転でき、逆倍率と合成して各変換の逆も得る。非零移動があれば共役で全移動を得る。なければ共通不動点を持ち、非定数解では原点を除きアフィンになるが、代入して定数項を比較すると引数の非定数多項式が定数となり矛盾。全射なら一方を1にしてアフィンとなるので",
                self.lbl(*premise)),
            Rule::AffineXY { premise } => format!(
                "{} は必要なら変数を交換して x≠0 で f(axy+g(x))=ax f(y)+h(x) の型（a≠0）。ax を新たな変数とする同倍率の補題から定数を含むアフィン関数に限るので",
                self.lbl(*premise)
            ),
            Rule::AffineDilation { premise } => format!(
                "{} に像倍率の補題を使う。定数なら既にアフィン。以下は非定数とする。x f(y) 型では像に含まれる半直線をずらした共通部分からアフィン性を得る。y f(x) 型では f(x)≠0 の点に限ってグラフの自己同型の交換子が平行移動となる。共通不動点は平方項と両立せず、非零移動を共役または差分で全入力に拡張する。加法性を得た後、倍率の乗法性または平方の符号によりアフィン関数となるので",
                self.lbl(*premise)
            ),
            Rule::LinearTail { premise } => format!(
                "{} で混合積を零にすると非負域の像が上方半直線を含む。従って平方像が覆う半直線で f は下に有界で、出力の移動量は十分大きい正数を全てとれる。傾きが異なれば緩い移動を繰り返して急な移動を可能なだけ逆行すると下界に反する。よって半直線でアフィン、平方像の式の一次項と定数項から切片は零。非負域全体に拡げ、混合積と比較して",
                self.lbl(*premise)
            ),
            Rule::AffineCofinite { premise } => format!(
                "{} では有限個を除き内側の多項式が全実数を動くので f は全単射。混合積の差から一定傾きの移動群を得る。群が零なら有限個を除き反比例となり原式と矛盾。整数回平行移動した点で差分をとると群を保つ倍率環上で各実数が二次以下の整元となる。この環は体であり、真部分体なら正の二次無理元で共役が負になるものとその平方根が同じ二次拡大に属して矛盾。従って移動群は全実数となり",
                self.lbl(*premise)
            ),
            Rule::AffinePunctured { premise } => format!(
                "{} で x≠0 なら t=xy は任意の実数。既にアフィンなら結論は自明なので以下ではそうでないと仮定する。両辺に f(t) をもつ型では像の半直線の重なりから切片が一致し、他の型ではグラフ点の二次式の差が平行移動になる。その二次式が x≠0 で一定なら f(x)² と xf(x) がともに一定で原点以外は零、原式の x=0 で原点も零となる。従って非零移動があり、原点の欠落は整数回移動した点から一次差分で補い、極化行列の交換子と跡で全倍率を得る。どちらもアフィン関数に限るので",
                self.lbl(*premise)
            ),
            Rule::AffineImage { premise } => format!(
                "{} で定数解は既にアフィンなので非定数とする。各 x で t↦W(x)+dxt は像 S を S の中に写す。倍率 −1 の変換で移動を反転でき、逆倍率を合成すれば各非零倍率の逆写像も S を保つ。非零移動があれば共役により全移動を得る。なければ交換子が自明で、倍率 −1 の変換の不動点 p が共通となる。x≠0 で W(x)=p(1−dx) だが、偶関数型では p=0 で全非零倍率により S は全非零実数を含み、W(0)=0 から S=ℝ。共通因子型では W(1/d)=0 から f(1/d)=0、x=1/d で左辺が定数なのに右辺は非定数で矛盾。よって定数解を除き全射で、x=1 で像の値を自由に動かせるからアフィン関数となるので",
                self.lbl(*premise)
            ),
            Rule::LinearScale { premise } => format!(
                "{} で混合倍率 G(x)=ax+b f(x) を用いる。右辺は x(cy+d f(y)) または c f(x)y。右辺が恒等的に零、または G≡0 なら既に線形。それ以外は一方を固定して全射。前者で c=0 なら x=1 で f(G(1)t)=dt が全 t で成立し線形。残りは同じ値を取る二点を比較して単射となり、右辺の第一因子が零となる x と f(y)=0 の y を選び f(0)=0。f(G(x)t) が変数分離し G は全射だから F=f/f(1) は乗法的。G(x)/G(1) は恒等写像または F の逆写像で乗法的だが、x と F(x) の非自明な一次結合なので平方の保存から F(x)=x。よって線形となるので",
                self.lbl(*premise)
            ),
            Rule::LinearRay { premise } => format!(
                "{} に半直線と混合積の補題を使う。定数解なら代入により零関数なので以下は非定数とする。平方に平方が対応する型は半直線の切片を比較する。混合積に対応する型では、半直線上の移動の横成分は、二重の移動または積の差分から全実数となり、加法関数に帰着する。整数倍の比較と偏極または移動の傾きから線形となり、原点も元の式で決まるので",
                self.lbl(*premise)
            ),
            Rule::AffineOrbit { premise } => format!(
                "{} は二次平行移動の補題の条件を満たす。半直線型では移動を全域に延ばすか、片側有界性から各移動の傾きが一致する。全域型でグラフが原点を通る直線なら自明。そうでなければ独立な二点がある。二次形式の対がグラフ上で一定なら、零の対は純平方の条件から不可能であり、非零の対なら二形式の非自明な一次結合が消える。二形式は比例せず（比例すれば交換子が特異）、よって有限個の方向に限られ各方向で非零の定値を取る点は高々二つとなり矛盾。従って差から非零移動を得る。平行移動群を二次形式の極化で保ち、可逆な交換子と跡から全実数倍の移動を得る。比例混合型では移動群の倍率環上で全実数が次数2以下の整元となるため、この環は実数体である。従っていずれもアフィン関数に限られるので",
                self.lbl(*premise)
            ),
            Rule::AffineProduct { premise } => format!(
                "{} で片方を非零に固定し積 t=xy を独立に動かす。f(t) と y f(x) を対応させる型なら、零関数以外では f は全単射。この非零関数の場合、x≠0 で x=1 と比べると入力の平行移動が出力のアフィン変換に対応し、不動点の有無によりその倍率 f(x)/(xf(1)) は 1。他の型では平方の差から f−f(0) の加法性を得て、±2x の式の和から ±x の式の和を引き、平方型の符号または偏極で線形となるので",
                self.lbl(*premise)
            ),
            Rule::AffineGraph { premise } => format!(
                "{} はグラフのアフィン対称性の型。定数解以外では、座標を交換する場合は基準の写像の逆を合成して交換を消す。両軸の倍率が等しい場合は同倍率の補題を使う。異なる場合は交換子とその共役から任意の入力の平行移動が得られるので F=f−f(0) は加法的。任意の非零倍率 r に対し F(rt)=s(r)F(t) となり、F(1)=0 なら F≡0 で非定数に反する。従って F/F(1) は実数体の自己準同型、従って恒等写像なので",
                self.lbl(*premise)
            ),
            Rule::AffineSquareShift { premise } => format!(
                "{} で一方の変数を固定すると f は全単射。他方の変数を固定し直して比べると、平方の差が全実数を動くので f または逆関数の増分が始点によらない。従って F=f−f(0) は加法的で、F∘F は恒等写像の非零有理数倍。平方側の変数の正負を入れ替えて足し、0 の場合の 2 倍を引く。両側が平方型なら F は非負半直線上で一定符号。F(y²) と F(y)² の組なら F(y)² は y² の定数倍。混合項なら F∘F の関係で F(z²)=r z F(z) に帰着し、z=1 から r=1。後二者は 1 を足した場合と比べ、いずれも F は線形なので",
                self.lbl(*premise)
            ),
            Rule::AdditiveSquare { add, sq } => format!(
                "{} より 0 以上の数どうしで f は加法的、{} より f(x²) = x·f(x)。このとき f は奇関数で、すべての実数で加法的になり、平方の式を x+1 と x で比べると f(x)=xf(1)（零関数も含む）なので",
                self.lbl(*add),
                self.lbl(*sq)
            ),
            Rule::AffineFF { premise } => format!(
                "{} は必要なら変数を交換して f(c f(x)f(y)+g(x))=d y f(x)+h(x) の型（cd≠0）。零関数なら既にアフィン。そうでなければ f(a)≠0 を選ぶ。x=a で右辺は y の全単射で左辺は f(y) だけで決まるから f は全単射。v=c f(a)f(y)+g(a) は全実数を走り、t=f(x)/f(a)≠0 のとき f(tv+g(x)−tg(a))=t f(v)+h(x)−th(a)。任意の非零 t に対して x は一意に定まるから同倍率の補題によりアフィンとなるので",
                self.lbl(*premise)
            ),
            Rule::ImportLemma { premise, lemma } => format!(
                "{} は方程式 {} であり、下の【補題】より、解は次に限るので",
                self.lbl(*premise),
                fmt_equation(lemma)
            ),
            Rule::Merge { facts, .. } => {
                let fs: Vec<String> = facts.iter().flatten().map(|f| self.lbl(*f)).collect();
                format!("{} より、どの場合でも成り立つので", fs.join(", "))
            }
        }
    }

    /// 変数名の付け替えだけの例化や、係数 1 つの自明な一次結合なら、その前提を返す（証明文では省略）
    fn alias_of(&self, f: Fact) -> Option<Fact> {
        let k = self.k;
        let rec = k.fact(f);
        match rec.rule() {
            Rule::Instantiate { premise, subst } if *premise != k.axiom() => {
                let pc = k.clause(*premise);
                let used: BTreeSet<u32> = pc.lits().iter().flat_map(|l| l.poly().vars()).collect();
                let mut targets = BTreeSet::new();
                for &i in &used {
                    let t = subst.get(i as usize)?;
                    // 変数名が変わらない（恒等的な）代入だけを省略する。名前が変わると前提の文と食い違うため
                    if *t != Poly::var(i) {
                        return None;
                    }
                    targets.insert(i);
                }
                if rec.clause().lits().len() == pc.lits().len() {
                    Some(*premise)
                } else {
                    None
                }
            }
            Rule::LinComb { items } if items.len() == 1 => {
                let (c, p, _) = &items[0];
                if c.as_const().map_or(false, |q| !q.is_zero()) && k.clause(*p).lits() == rec.clause().lits() {
                    Some(*p)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn emit(&mut self, f: Fact, indent: &str) {
        if self.label.contains_key(&f) {
            return;
        }
        if let Some(p) = self.alias_of(f) {
            self.emit(p, indent);
            let l = self.label[&p];
            self.label.insert(f, l);
            return;
        }
        let i = self.next;
        self.next += 1;
        self.label.insert(f, i);
        let reason = self.reason(f);
        let stmt = fmt_clause(self.k.clause(f), &Names::plain());
        let _ = writeln!(self.out, "{}({}) {}: {}", indent, i, reason, stmt);
    }
}

/// 解の族の表示（パラメータは c, c1, c2, …）
pub fn fmt_family(fam: &fe_kernel::Family) -> String {
    let np = fam.params().len();
    let name = move |i: usize| if np == 1 { "c".to_string() } else { format!("c{}", i + 1) };
    let pf = move |a: &Atom| match a {
        Atom::Var(i) if *i >= 2 => Some(name((*i - 2) as usize)),
        _ => None,
    };
    let n = Names { param: Some(&pf) };
    let mut s = format!("f(x) = {}", fmt_poly(fam.template(), &n));
    if np > 0 {
        let ps: Vec<String> = (0..np).map(name).collect();
        s.push_str(&format!("（{} は任意の実数）", ps.join(", ")));
    }
    s
}

/// 加法的な族の表示: f(x) = A(x) + g(x)（A は任意の加法的関数、パラメータは c, c1, …）
pub fn fmt_add_family(fam: &fe_kernel::AddFamily) -> String {
    let np = fam.params().len();
    let name = move |i: usize| if np == 1 { "c".to_string() } else { format!("c{}", i + 1) };
    let pf = move |a: &Atom| match a {
        Atom::Var(i) if *i >= 2 => Some(name((*i - 2) as usize)),
        _ => None,
    };
    let n = Names { param: Some(&pf) };
    let t = fam.template();
    let mut s = if t.is_zero() {
        "f(x) = A(x)".to_string()
    } else {
        let g = fmt_poly(t, &n);
        if g.starts_with('-') {
            format!("f(x) = A(x) - {}", &g[1..].trim_start())
        } else {
            format!("f(x) = A(x) + {}", g)
        }
    };
    let mut notes = vec![match fam.kind() {
        fe_kernel::AddKind::RankOne { a, b, c } => return format!(
            "f(x) = ({a})x + ({b})P(x)（P は P(1)={c} を満たす任意の有理数値加法的関数）"
        ),
        fe_kernel::AddKind::Free => "A は任意の加法的関数".to_string(),
        fe_kernel::AddKind::Involution => "A は A(A(x)) = x を満たす任意の加法的関数".to_string(),
        fe_kernel::AddKind::Projection => "A は A(A(x)) = A(x) を満たす任意の加法的関数".to_string(),
    }];
    if np > 0 {
        let ps: Vec<String> = (0..np).map(name).collect();
        notes.push(format!("{} は任意の実数", ps.join(", ")));
    }
    s.push_str(&format!("（{}）", notes.join("、")));
    s
}

/// 多項式の族 b のすべての関数が多項式の族 a に含まれるか（表示で重複を省くため。証明には使わない）。
/// a の各パラメータが x のある 1 つのべきの係数としてだけ 1 次で現れる（c、cx、x + c、c₁x + c₂ など）とき、
/// b − a(パラメータ = 0) の x の各べきの係数を、そのべきのパラメータに割り当てられれば含まれる。
pub fn family_subsumes(a: &fe_kernel::Family, b: &fe_kernel::Family) -> bool {
    if a.template() == b.template() && a.params().len() == b.params().len() {
        return true;
    }
    let na = a.params().len() as u32;
    if na == 0 {
        return false;
    }
    let xdeg = |m: &fe_kernel::Mono| m.factors().iter().filter(|(t, _)| *t == Atom::Var(0)).map(|(_, e)| *e).sum::<u32>();
    // a のパラメータ j → (x の指数, 係数)
    let mut pos: Vec<Option<(u32, Q)>> = vec![None; na as usize];
    for (m, c) in a.template().terms() {
        let ps: Vec<&(Atom, u32)> = m.factors().iter().filter(|(t, _)| matches!(t, Atom::Var(i) if *i >= 2)).collect();
        if ps.is_empty() {
            continue;
        }
        if ps.len() != 1 || ps[0].1 != 1 || m.factors().iter().any(|(t, _)| !matches!(t, Atom::Var(_))) {
            return false;
        }
        let j = match ps[0].0 {
            Atom::Var(i) => (i - 2) as usize,
            _ => return false,
        };
        if pos[j].is_some() {
            return false;
        }
        pos[j] = Some((xdeg(m), c.clone()));
    }
    // b のパラメータは別の番号にずらす
    let mut sb = vec![Poly::var(0), Poly::var(1)];
    for k in 0..b.params().len() as u32 {
        sb.push(Poly::var(100 + k));
    }
    let b2 = b.template().subst_vars(&sb);
    let mut z = vec![Poly::var(0), Poly::var(1)];
    for _ in 0..na {
        z.push(Poly::zero());
    }
    let d = b2.sub(&a.template().subst_vars(&z));
    let mut exps: Vec<u32> = d.terms().iter().map(|(m, _)| xdeg(m)).collect();
    exps.sort();
    exps.dedup();
    let mut used = vec![false; na as usize];
    for e in exps {
        match (0..na as usize).find(|&j| !used[j] && matches!(&pos[j], Some((pe, _)) if *pe == e)) {
            Some(j) => used[j] = true,
            None => return false,
        }
    }
    true
}

/// 表示用: 他の族に含まれる多項式の族を省いた一覧（同じ族どうしは先のものを残す）
pub fn display_families(fams: &[fe_kernel::Family]) -> Vec<&fe_kernel::Family> {
    let mut out = Vec::new();
    for (i, f) in fams.iter().enumerate() {
        let dominated = fams.iter().enumerate().any(|(j, g)| j != i && family_subsumes(g, f) && !(family_subsumes(f, g) && j > i));
        if !dominated {
            out.push(f);
        }
    }
    out
}

/// 多項式の族 g'(x; p̄) のすべての関数が加法的な族 {A + t} に含まれるか（表示で重複を省くため）。
/// t = 0 なら g' が x について斉次 1 次（ax の形）、t が単独のパラメータ c なら g' が x の 1 次以下なら含まれる。
/// 区間 (lo, hi) 上の値の関数（x の多項式、次数 1 以下）が任意の区間の制約を満たすか（判定できなければ false）
fn piece_within(g: &Poly, pc: &fe_kernel::ArbPiece, lo: &Option<Q>, hi: &Option<Q>) -> bool {
    use fe_kernel::ArbPiece;
    use num_traits::{Signed, Zero};
    match pc {
        ArbPiece::SignedLayer(_) | ArbPiece::FieldLift{..} | ArbPiece::Valuation(..) | ArbPiece::LogCone(_) | ArbPiece::FieldMap { .. } | ArbPiece::LogMap { .. } => false,
        ArbPiece::Fixed(h) => h == g,
        ArbPiece::Free => true,
        ArbPiece::Choice(a, b) => a == g || b == g,
        ArbPiece::NonNeg | ArbPiece::NonPos => {
            // g = a·x + c（パラメータなし）だけを扱う
            let mut a = Q::zero();
            let mut c = Q::zero();
            for (m, k) in g.terms() {
                if m.is_one() {
                    c = k.clone();
                } else if m.factors() == [(Atom::Var(0), 1)] {
                    a = k.clone();
                } else {
                    return false;
                }
            }
            let sgn = if matches!(pc, ArbPiece::NonNeg) { Q::one() } else { -Q::one() };
            // 区間の両端（無限なら傾きの符号）で s·g ≥ 0 なら区間全体で s·g ≥ 0（1 次式なので）
            let ok_end = |e: &Option<Q>, toward_minus: bool| -> bool {
                match e {
                    Some(t) => !((&a * t + &c) * &sgn).is_negative(),
                    None => {
                        let slope = if toward_minus { -a.clone() } else { a.clone() } * &sgn;
                        slope.is_positive() || (slope.is_zero() && !(&c * &sgn).is_negative())
                    }
                }
            };
            ok_end(lo, true) && ok_end(hi, false)
        }
    }
}

/// 多項式の族（パラメータなし）が任意の区間をもつ族に含まれるか（表示で省くため）
pub fn family_in_arb(fam: &fe_kernel::Family, arb: &fe_kernel::ArbFamily) -> bool {
    if !fam.params().is_empty() {
        return false;
    }
    let g = fam.template();
    arb.pieces().iter().enumerate().all(|(i, pc)| {
        let (lo, hi) = arb.interval(i);
        if i % 2 == 1 {
            let b = Poly::constant(lo.clone().unwrap());
            match pc {
                fe_kernel::ArbPiece::Fixed(h) => h.subst_vars(&[b.clone()]) == g.subst_vars(&[b]),
                _ => false,
            }
        } else {
            piece_within(g, pc, &lo, &hi)
        }
    })
}

/// 区分的な族が任意の区間をもつ族に含まれるか（区切り点が同じときだけ判定する）
pub fn pw_in_arb(pw: &fe_kernel::PwFamily, arb: &fe_kernel::ArbFamily) -> bool {
    if pw.breaks() != arb.breaks() {
        return false;
    }
    arb.pieces().iter().enumerate().all(|(i, pc)| {
        let (lo, hi) = arb.interval(i);
        let g = &pw.pieces()[i];
        if i % 2 == 1 {
            let b = Poly::constant(lo.clone().unwrap());
            match pc {
                fe_kernel::ArbPiece::Fixed(h) => h.subst_vars(&[b.clone()]) == g.subst_vars(&[b]),
                _ => false,
            }
        } else {
            piece_within(g, pc, &lo, &hi)
        }
    })
}

pub fn subsumed_by_additive(fam: &fe_kernel::Family, add: &fe_kernel::AddFamily) -> bool {
    let xdeg = |m: &fe_kernel::Mono| m.factors().iter().filter(|(a, _)| *a == Atom::Var(0)).map(|(_, e)| *e).sum::<u32>();
    let terms = fam.template().terms();
    let t = add.template();
    if add.kind() != fe_kernel::AddKind::Free {
        // 条件つき: パラメータのない ax で、a² = 1（対合）または a² = a（射影）
        if !fam.params().is_empty() || !terms.iter().all(|(m, _)| xdeg(m) == 1 && m.factors().len() == 1) {
            return false;
        }
        let a = terms.first().map(|(_, c)| c.clone()).unwrap_or_else(|| Q::from_integer(0.into()));
        return match add.kind() {
            fe_kernel::AddKind::RankOne { .. } => false,
            fe_kernel::AddKind::Involution => a.clone() * a.clone() == Q::from_integer(1.into()),
            _ => a.clone() * a.clone() == a,
        };
    }
    if t.is_zero() {
        terms.iter().all(|(m, _)| xdeg(m) == 1)
    } else if *t == Poly::var(2) {
        terms.iter().all(|(m, _)| xdeg(m) <= 1)
    } else {
        false
    }
}

/// 加法的な族を代入した両辺（A を有理数係数の和について展開したもの。A(m) を "A(m)" と表示する）
fn additive_sides(k: &Kernel, fam: &fe_kernel::AddFamily) -> (String, String) {
    let (l, r) = k.equation();
    let t = fam.template().clone();
    let np = fam.params().len() as u32;
    let apply = |p: &Poly| {
        p.transform(&mut |a| match a {
            Atom::F(arg) => {
                let mut out = Poly::zero();
                for (m, c) in arg.terms() {
                    let inner = match m.factors() {
                        [(Atom::F(u), 1)] => Some((**u).clone()),
                        _ => None,
                    };
                    let term = match (fam.kind(), inner) {
                        (fe_kernel::AddKind::Involution, Some(u)) => u,
                        (fe_kernel::AddKind::Projection, Some(u)) => Poly::f(u),
                        _ => Poly::f(Poly::mono(m.clone(), Q::from_integer(1.into()))),
                    };
                    out = out.add(&term.scale(c));
                }
                let mut s = vec![(*arg).clone(), Poly::var(1)];
                for i in 0..np {
                    s.push(Poly::var(2 + i));
                }
                out.add(&t.subst_vars(&s))
            }
            other => Poly::from_atom(other),
        })
    };
    let params = fam.params().len();
    let pn = move |i: u32| if params == 1 { "c".to_string() } else { format!("c{}", i + 1) };
    let pf = move |a: &Atom| match a {
        Atom::Var(i) if *i >= 2 => Some(pn(i - 2)),
        _ => None,
    };
    let n = Names { param: Some(&pf) };
    // 展開後の f はすべて A を表す
    let show = |p: &Poly| fmt_poly(p, &n).replace("f(", "A(");
    (show(&apply(l)), show(&apply(r)))
}

/// 加法的な族が解であることの確認文（検算・病的な解の存在の説明に使う。正しさは検証核が確認済み）
fn additive_check(k: &Kernel, fam: &fe_kernel::AddFamily) -> String {
    if let fe_kernel::AddKind::RankOne { a, b, c } = fam.kind() {
        let (l, r) = k.equation();
        let show = |t| fmt_poly(&fe_kernel::kernel::expand_rank_one(t, a, b, c), &Names::plain()).replace("f(", "P(");
        return format!("{} を代入する。P の値は有理数なので積の中で係数として P の外に出せる。加法性と P(1)={c} で展開すると左辺は {}、右辺は {} で一致。1, √2 を含むハメル基底で P(1)={c}, P(√2)=1、他を 0 として有理数上線形に延長すると実数上線形でない解を得る。", fmt_add_family(fam), show(l), show(r));
    }
    let (l, r) = additive_sides(k, fam);
    let (rule, example) = match fam.kind() {
        fe_kernel::AddKind::RankOne { .. } => unreachable!(),
        fe_kernel::AddKind::Free => ("", "ハメル基底を使う"),
        fe_kernel::AddKind::Involution => ("、A(A(t)) = t", "ハメル基底を 2 つに分け、一方で t ↦ t、他方で t ↦ −t とする"),
        fe_kernel::AddKind::Projection => ("、A(A(t)) = A(t)", "ハメル基底を 2 つに分け、一方で t ↦ t、他方で t ↦ 0 とする"),
    };
    format!(
        "{} を代入し、A(有理数係数の和) = 有理数係数の A の和{} で展開すると 左辺 = {}、右辺 = {} で一致する。\n\
         {}と ax の形でない A も作れるので、これらには病的な解が含まれる。",
        fmt_add_family(fam),
        rule,
        l,
        r,
        example
    )
}

/// 解の集合は未確定だが、任意の加法的関数を含む族が解であること（病的な解の存在）の報告
pub fn render_additive_exist(k: &Kernel, fam: &fe_kernel::AddFamily) -> String {
    format!("【病的な解の存在】\n{}\nほかに解があるかどうかは示せていない。\n", additive_check(k, fam))
}

/// 任意の区間をもつ族の表示（例: 「f(x) = x（x ≥ 0）、x < 0 では 0 以上の任意の値」）
pub fn fmt_arb(fam: &fe_kernel::ArbFamily) -> String {
    use fe_kernel::ArbPiece;
    let n = Names::plain();
    let br = fam.breaks();
    let pcs = fam.pieces();
    if let [ArbPiece::SignedLayer(rows)] = pcs {
        return format!("有理数体上自明な任意の付値 v:R→Q∪{{∞}}（加法表記、v(0)=∞）を選ぶ。v(t) が負・零・正（∞を含む）の順に [p,n,b] を {:?} から選び、t≥0 なら f(t)=pt+b、t<0 なら f(t)=nt+b。",rows);
    }
    if let [ArbPiece::FieldLift{m,h,c,s,residual}] = pcs {
        let g=if *residual {"t/a(t)"} else {"sgn(t)a(t)"};
        return format!("K を実代数的数体、A を R から正の K 元の対数空間への任意の有理線形射影とする。t≠0 で a(t)=exp(A(log|t|))、a(0)=1 とし、G(t)={g}（G(0)=0）、f(t)=({m})t+({h})+({s})G(t−({c}))。");
    }
    if let [ArbPiece::Valuation(r)] = pcs {
        return format!("有理数体上自明な任意の付値 v:R→Q∪{{∞}}（加法表記、v(0)=∞）を取る。v(t) が負・零・正（∞を含む）の順に (m,b) を {:?} から選び、f(t)=mt+b とする。",r);
    }
    if let [ArbPiece::LogCone([a,b,c,d])] = pcs {
        return format!("任意の有理線形写像 L:R→Q（正の有理数の対数で零）を選ぶ。f(0)=0。t≠0 の色を L(log|t|)>0 なら1、他は0とする。f(t)/t は色0,1の順に t>0 で ({a},{b})、t<0 で ({c},{d})。");
    }
    if let [ArbPiece::FieldMap {scale,residual}] = pcs {
        return format!("K を実代数的数体、A を実数から log(K の正元) への任意の有理線形射影（像上で恒等）とする。t≠0 で a(t)=exp(A(log|t|))、a(0)=1 として f(t)=({scale})·{}", if *residual {"t/a(t)"} else {"sgn(t) a(t)（sgn(0)=0）"});
    }
    if let [ArbPiece::LogMap {scale,bound,projection}] = pcs {
        return format!("f(0)=0、t≠0 で f(t)=({}) sgn(t) exp(A(log|t|))。A は 1 から {} までの自然数の対数を固定する任意の有理線形{}",
                       scale,bound,if *projection {"射影（A²=A）"} else {"対合（A²=I）"});
    }
    let desc = |p: &ArbPiece| -> (bool, String) {
        match p {
            ArbPiece::SignedLayer(_) | ArbPiece::FieldLift{..} | ArbPiece::Valuation(..) | ArbPiece::LogCone(_) | ArbPiece::FieldMap { .. } | ArbPiece::LogMap { .. } => unreachable!(),
            ArbPiece::Fixed(g) => (true, fmt_poly(g, &n)),
            ArbPiece::Free => (false, "任意の値".into()),
            ArbPiece::NonNeg => (false, "0 以上の任意の値".into()),
            ArbPiece::NonPos => (false, "0 以下の任意の値".into()),
            ArbPiece::Choice(a, b) => (false, format!("各点で {} か {} のどちらか（点ごとに任意に選ぶ）", fmt_poly(a, &n), fmt_poly(b, &n))),
        }
    };
    let mut fixed: Vec<String> = Vec::new();
    let mut free: Vec<String> = Vec::new();
    // 区切り点の値が隣の固定の区間の式と一致するなら、その区間に含めて「x ≥ b」「x ≤ b」と書く
    let mut merged: Vec<bool> = vec![false; pcs.len()];
    let mut closed_side: Vec<Option<&str>> = vec![None; pcs.len()];
    for k in 0..br.len() {
        let pi = 2 * k + 1;
        if let ArbPiece::Fixed(pv) = &pcs[pi] {
            let bp = Poly::constant(br[k].clone());
            let v = pv.subst_vars(&[bp.clone()]);
            if let ArbPiece::Fixed(g) = &pcs[pi + 1] {
                if g.subst_vars(&[bp.clone()]) == v && closed_side[pi + 1].is_none() {
                    merged[pi] = true;
                    closed_side[pi + 1] = Some("left");
                    continue;
                }
            }
            if let ArbPiece::Fixed(g) = &pcs[pi - 1] {
                if g.subst_vars(&[bp]) == v && closed_side[pi - 1].is_none() {
                    merged[pi] = true;
                    closed_side[pi - 1] = Some("right");
                }
            }
        }
    }
    for (i, p) in pcs.iter().enumerate() {
        if merged[i] {
            continue;
        }
        let (lo, hi) = fam.interval(i);
        let (lt, gt) = match closed_side[i] {
            Some("left") => ("≤", "≥"),
            Some("right") => ("≤", "≥"),
            _ => ("<", ">"),
        };
        let (lop, hop) = match closed_side[i] {
            Some("left") => (gt, "<"),
            Some("right") => (">", lt),
            _ => (gt, lt),
        };
        let cond = match (&lo, &hi) {
            (Some(a), Some(b)) if a == b => format!("x = {}", fmt_q(a)),
            (None, Some(b)) => format!("x {} {}", hop, fmt_q(b)),
            (Some(a), None) => format!("x {} {}", lop, fmt_q(a)),
            (Some(a), Some(b)) => format!("{} {} x {} {}", fmt_q(a), if lop == "≥" { "≤" } else { "<" }, hop, fmt_q(b)),
            (None, None) => "すべての x".into(),
        };
        let (is_fixed, d) = desc(p);
        if is_fixed {
            fixed.push(format!("{}（{}）", d, cond));
        } else {
            let sp = if d.chars().next().map_or(false, |c| c.is_ascii_alphanumeric()) { " " } else { "" };
            free.push(format!("{} では{}{}", cond, sp, d));
        }
    }
    let _ = br;
    format!("f(x) = {}、{}", fixed.join("、"), free.join("、"))
}

/// 任意の区間をもつ族による病的な解の存在の説明（検証核の検証 verify_arbitrary の内容）
pub fn render_arb_exist(_k: &Kernel, fam: &fe_kernel::ArbFamily) -> String {
    if let [fe_kernel::ArbPiece::SignedLayer(_)] = fam.pieces() {
        return format!("【病的な解の存在：符号付き付値層】\n{}\n両辺の差を整理し、残る引数を内側から扱う。各変数の正負零と付値を独立に分け、非零変数は符号と絶対値の積で表す。零多項式では最後の切片、他では係数に現れる符号を全て許す。単項式の付値は指数と変数の付値の内積。最小値が一意ならその値、同点ならそれ以上の全層（零入力の∞も含む）を許す。可能な一次式が一致するときのみ置換する。各引数の各変数の次数は2以下で、付値比較は座標軸と絶対比1/2,1,2の境界とその間を調べれば十分。全場合で差が恒等的に零になる。\n実数の超越基底の各元に独立に−1,0,1の重みを与え、有理係数多項式の最小重みで付値を作る。最低次部分の積は非零なので商にも延び、付値延長定理で実数体へ延長できる（代数元の最小多項式で最小値が重なるため値は有理数）。異なる二行に対し一次式が異なる側の符号で各基底元の絶対値を評価すれば、交点は高々有理点なので二行の選択を復元できる。連続体濃度を超える解があり有限区分多項式では尽くせない。全解の決定ではない。\n",fmt_arb(fam));
    }
    if let [fe_kernel::ArbPiece::FieldLift{c,residual,..}] = fam.pieces() {
        let rule=if *residual {
            "r=G(X), s=G(Y) とおく。引数は零または r^i s^j H(a(X),a(Y))。H は非零係数が同符号なので符号一定の非零代数的数。G は r,s を固定し H をその符号に写す。"
        } else {
            "引数は零または X^i Y^j H(G(X),G(Y))。H は有理係数多項式で値が K に属すので、G は H の値を固定し、X,Y を G(X),G(Y) に置換する。"
        };
        return format!("【病的な解の存在：アフィン補正付き倍率分解】\n{}\n両辺の差で共通項を消去し、x=X+({c}), y=Y+({c}) と変数を取り直して上の f の式を内側から代入する。整理後の差に残る G の引数だけを順に扱う。G は零を含めて乗法的。{rule}以上で差が形式的に零となる。正の代数的数の対数は可算な有理ベクトル空間で、その基底を実数のハメル基底に延長し、追加元ごとに 0 または log 2 を独立指定できる。平行移動と一次式の加算と非零倍率は可逆なので異なる選択は異なる解となる。連続体濃度を超える解があり有限区分多項式では尽くせない。全解の決定ではない。\n",fmt_arb(fam));
    }
    if let [fe_kernel::ArbPiece::Valuation(..)] = fam.pieces() {
        return format!("【病的な解の存在：付値の層】\n{}\n両辺の差をとり、各変数が零かどうかで分けて内側から展開する。各引数で各変数の指数は2以下。単項式の付値は指数と変数の付値の内積。最小値が一意なら和の付値はその値、同点ならそれ以上の全符号を許す。同点で和が零になる場合も∞として正の側に含める。可能な傾きと切片が一致する場合だけ置換し、全場合で恒等的に差が零。付値の比較は座標軸と絶対比1/2,1,2の境界および間の各領域を調べれば尽くせる。\n実数の超越基底の各元に独立に −1,0,1 の重みを指定し、多項式の項の最小重みをとる。最小部分の積が非零なので乗法について加法的で、商に延ばせる。付値延長定理で実数体へ延長できる（代数元の最小多項式で最小付値が重なるので値は有理数）。一次式の異なる二つの重みを選べば、交点は有理数に限られるので各超越基底元の絶対値に適当な符号を付けた入力で選択を復元できる。よって連続体濃度を超える解があり有限区分多項式では尽くせない。全解の決定ではない。\n",fmt_arb(fam));
    }
    if let [fe_kernel::ArbPiece::LogCone(_)] = fam.pieces() {
        return format!("【病的な解の存在：積の二色分解】\n{}\nまず両辺の差をとり、共通項を消去する。以下で評価する引数はこの差に残った f の引数だけで、消えた項には条件を課さない。非零有理数倍と正整数乗で色は不変。同色同士の積も同色（対数の和）。x,y の正負零を分け、非零変数と積の色はこの条件が許す全通りを調べる。単項式では xy の共通乗をくくり、残る因子との色が同じならその色を使う。定数は色0、零では f(0)=0。色によらず倍率が同じなら絶対値の多項式の係数が同符号であることから引数の符号だけで評価できる。内側から順に置換すると全場合で両辺が形式的に一致する。正の有理数の対数の張る可算な空間の基底を実数のハメル基底に延長し、追加元ごとに ±1 を独立に指定する。少なくとも片方の半直線で倍率が異なるため、その符号で各追加元の指数関数値の絶対値を持つ入力を取れば選択を復元できる。解は連続体濃度を超え、有限区分多項式では尽くせない。全解の決定ではない。\n",fmt_arb(fam));
    }
    if let [fe_kernel::ArbPiece::FieldMap {residual,..}] = fam.pieces() {
        let rule=if *residual {
            "r=x/a(x), s=y/a(y) とおく。R(t)=t/a(t) は r,s を固定し、正の実代数的数を 1 に写す。各引数は零か r^i s^j H(a(x),a(y)) で H の非零係数は同符号。H は符号一定の非零代数的数なので、R の値は r^i s^j に H の符号を掛けたもの。"
        } else {
            "P(t)=sgn(t) a(t) は値が K に属し K 上で恒等。各引数は零か x^i y^j H(P(x),P(y)) で H は有理係数多項式。その値は K に属するので、P の値は P(x)^i P(y)^j H(P(x),P(y))。H が零でもよい。"
        };
        return format!("【病的な解の存在：代数的倍率分解】\n{}。まず両辺の差をとり、共通項を消去する。以下で評価する引数はこの差に残った f の引数だけで、消えた項には条件を課さない。倍率を除いた写像は A の加法性から乗法的で、零を零に写す。{rule}内側からこの変換と倍率の乗算を行うと、両辺は形式多項式として一致する。\n正の代数的数は正の整数乗根で閉じるので対数は可算な有理ベクトル空間。その基底を実数のハメル基底に延長し、補った各基底元を独立に 0 または log 2 に写せる。非零倍率ゆえ異なる射影は異なる解を与え、連続体濃度より多いため有限区分多項式では尽くせない。全解の決定ではない。\n",fmt_arb(fam));
    }
    if let [fe_kernel::ArbPiece::LogMap {projection,..}] = fam.pieces() {
        return format!("【病的な解の存在】\n{}。\n倍率を除いた関数を χ とすると、χ は零も含めて乗法的で χ(χ(t))={}。χ の引数を内側から単項式に整理し、係数は分子・分母が固定範囲内なので不変、変数には乗法性と合成則を使う。x,y,χ(x),χ(y) の多項式として両辺は一致する。固定する有限個の対数の張る空間の基底を実数のハメル基底に延長し、残りの各基底元ごとに保存または{}を選べる。解は連続体濃度を超え、有限区分多項式で表せないものを含む。全解の決定ではない。\n",
            fmt_arb(fam), if *projection {"χ(t)"} else {"t"}, if *projection {"零化"} else {"符号反転"});
    }
    format!(
        "【病的な解の存在】\n{} は、任意に選べる区間での値をどのように選んでも解である。\n\
         x, y の符号（負・0・正）で場合を分け、f の各引数が属する区間を符号から決めて（決まらなければ区間ごとに分けて）f を展開し、\
         任意に選べる区間での値 f(t) は引数 t ごとに独立な記号（0 以上・0 以下などの制約つき、各点の選択は 2 通りに分ける）として、\
         有界区間では変数の絶対値を端点で抑えた単項式評価も使い、両立しない条件を除いて両辺が恒等的に一致することを確かめた。\n\
         任意に選べる点は無数にあるので、この族は区分的な式で書けない解（各点の選び方がルベーグ可測でないものなど）を含む。\n\
         ほかに解があるかどうかは示せていない。\n",
        fmt_arb(fam)
    )
}

/// 有理数と無理数で式を変える族の表示
pub fn fmt_qsplit(fam: &fe_kernel::QsFamily) -> String {
    let n = Names::plain();
    if fam.algebraic() {
        return format!("f(x) = {}（x が実代数的数）, {}（x が超越数）",fmt_poly(fam.g_rat(),&n),fmt_poly(fam.g_irr(),&n));
    }
    format!("f(x) = {}（x が有理数）, {}（x が無理数）", fmt_poly(fam.g_rat(), &n), fmt_poly(fam.g_irr(), &n))
}

/// 有理数と無理数で式を変える族による病的な解の存在の説明（検証核の検証 verify_rational_split の内容）
pub fn render_qsplit_exist(_k: &Kernel, fam: &fe_kernel::QsFamily) -> String {
    if fam.algebraic() {
        return format!("【病的な解の存在】\n{} は解である。実代数的数は体をなし、超越数に代数的係数の非定数多項式を適用した値は超越数である（代数性の推移律）。変数の所属で場合分けし、内側から引数の所属を判定する。判定不能なら両方を調べ、条件が矛盾する場合を除いて両辺の差が恒等的に零となる。二つの集合はともに稠密で、二式の一致する点は有限個なので区分多項式では書けない。全解の決定ではない。\n",fmt_qsplit(fam));
    }
    format!(
        "【病的な解の存在】\n{} は解である。\n\
         各変数が有理数か無理数かで場合を分け、f の各引数が有理数か無理数かを内側から決めて f を展開すると、\
         どの場合も左辺と右辺が一致する。\n\
         有理数と無理数で式が異なるので、この関数は多項式や区分的な式では書けない。\n\
         ほかに解があるかどうかは示せていない。\n",
        fmt_qsplit(fam)
    )
}

/// 区分的な族の表示（区切り点の値が隣の区間の式と一致すればまとめる）
pub fn fmt_pw(fam: &fe_kernel::PwFamily) -> String {
    let n = Names::plain();
    let br = fam.breaks();
    let pcs = fam.pieces();
    if fam.free_origin() {
        return format!("f(x) = {}（x < 0）, 任意の実数 α（x = 0）, {}（x > 0）",fmt_poly(&pcs[0],&n),fmt_poly(&pcs[2],&n));
    }
    let mut parts: Vec<String> = Vec::new();
    let qs = |q: &Q| fmt_q(q);
    for (k, b) in br.iter().enumerate() {
        let left = &pcs[2 * k];
        let pt = &pcs[2 * k + 1];
        let right = &pcs[2 * k + 2];
        let bp = Poly::constant(b.clone());
        let pv = pt.subst_vars(&[bp.clone()]);
        let lo = if k == 0 { None } else { Some(br[k - 1].clone()) };
        // 左の区間
        let lcond = match &lo {
            None => format!("x < {}", qs(b)),
            Some(l) => format!("{} < x < {}", qs(l), qs(b)),
        };
        if k == 0 || true {
            let left_closed = left.subst_vars(&[bp.clone()]) == pv;
            let right_closed = right.subst_vars(&[bp.clone()]) == pv;
            if k == 0 {
                if left_closed && !right_closed {
                    parts.push(format!("{}（x ≤ {}）", fmt_poly(left, &n), qs(b)));
                } else {
                    parts.push(format!("{}（{}）", fmt_poly(left, &n), lcond));
                }
            }
            if !left_closed && !right_closed {
                parts.push(format!("{}（x = {}）", fmt_poly(&pv, &n), qs(b)));
            }
            let hi = br.get(k + 1);
            let rcond = match (hi, right_closed && !(left_closed && !right_closed) && !(left_closed && right_closed && false)) {
                (None, true) => format!("x ≥ {}", qs(b)),
                (None, false) => format!("x > {}", qs(b)),
                (Some(h), true) => format!("{} ≤ x < {}", qs(b), qs(h)),
                (Some(h), false) => format!("{} < x < {}", qs(b), qs(h)),
            };
            let rc = if left_closed && !right_closed { rcond.replace('≥', ">").replace("≤ x", "< x") } else { rcond };
            parts.push(format!("{}（{}）", fmt_poly(right, &n), rc));
        }
    }
    format!("f(x) = {}", parts.join(", "))
}

/// 方程式の表示
pub fn fmt_equation(k: &Kernel) -> String {
    let (l, r) = k.equation();
    let n = Names::plain();
    format!("{} = {}", fmt_poly(l, &n), fmt_poly(r, &n))
}

/// 族を方程式に代入した両辺（検算の表示用。正しさは検証核が確認済み）
fn substituted_sides(k: &Kernel, fam: &fe_kernel::Family) -> (Poly, Poly) {
    let (l, r) = k.equation();
    let t = fam.template().clone();
    let np = fam.params().len() as u32;
    let apply = |p: &Poly| {
        p.transform(&mut |a| match a {
            Atom::F(arg) => {
                let mut s = vec![(*arg).clone(), Poly::var(1)];
                for i in 0..np {
                    s.push(Poly::var(2 + i));
                }
                t.subst_vars(&s)
            }
            other => Poly::from_atom(other),
        })
    };
    (apply(l), apply(r))
}

fn render_branch(ctx: &mut Ctx, b: BranchId, need: &BTreeSet<Fact>, depth: usize, path: &str) {
    let k = ctx.k;
    let indent = "  ".repeat(depth);
    let r = k.branch(b);
    // この枝の必要な事実（作られた順）
    let mine: Vec<Fact> = need.iter().copied().filter(|f| k.fact(*f).branch() == b).collect();
    for f in &mine {
        if matches!(k.fact(*f).rule(), Rule::Hypothesis { .. }) {
            continue;
        }
        // 前提が先に出ていることを保証（祖先の枝で未出力のものがあれば先に出す）
        ctx.emit(*f, &indent);
    }
    if let Some(f) = r.contradiction() {
        let _ = writeln!(ctx.out, "{}{} は矛盾なので、この場合は起こらない。", indent, ctx.lbl(f));
        return;
    }
    if let Some((f, fam)) = r.solution() {
        let _ = writeln!(ctx.out, "{}{} より、この場合は {} である。", indent, ctx.lbl(*f), fmt_family(fam));
        return;
    }
    if let Some((fs, fam)) = r.pw_solution() {
        let mut ls: Vec<String> = fs.iter().map(|f| ctx.lbl(*f)).collect();
        ls.dedup();
        let _ = writeln!(ctx.out, "{}{} より、この場合は {} である。", indent, ls.join(", "), fmt_pw(fam));
        return;
    }
    if let Some((fs, fam)) = r.add_solution() {
        let what = if fam.g().is_zero() {
            "f は加法的".to_string()
        } else {
            format!("f(x) - ({}) は加法的", fmt_poly(fam.g(), &Names::plain()))
        };
        let mut reason = format!("{} より {}", ctx.lbl(fs[0]), what);
        if let Some(c) = fs.get(1) {
            reason.push_str(&format!("、{} より {}", ctx.lbl(*c), fmt_clause(k.clause(*c), &Names::plain())));
        }
        let _ = writeln!(ctx.out, "{}{}なので、この場合は {} である。", indent, reason, fmt_add_family(fam));
        return;
    }
    let children = r.children().to_vec();
    if children.is_empty() {
        let _ = writeln!(ctx.out, "{}この場合は未解決。", indent);
        return;
    }
    let n = Names::plain();
    match r.split() {
        Some(Split::Components { fact }) => {
            let _ = writeln!(ctx.out, "{}{} より、次の {} つの場合に分ける。", indent, ctx.lbl(*fact), children.len());
        }
        Some(Split::ExcludedMiddle { clause, .. }) => {
            let _ = writeln!(ctx.out, "{}「{}」が成り立つかどうかで場合を分ける。", indent, fmt_clause(clause, &n));
        }
        None => {}
    }
    for (i, &c) in children.iter().enumerate() {
        let cp = if path.is_empty() { format!("{}", i + 1) } else { format!("{}-{}", path, i + 1) };
        let hyps: Vec<Fact> = k.branch(c).hyps().to_vec();
        let mut hs = Vec::new();
        for h in &hyps {
            let j = ctx.next;
            ctx.next += 1;
            ctx.label.insert(*h, j);
            hs.push(format!("({}) {}", j, fmt_clause(k.clause(*h), &n)));
        }
        let extra = match r.split() {
            Some(Split::ExcludedMiddle { consts, .. }) if i == 1 && !consts.is_empty() => {
                let cs: Vec<String> = consts.iter().map(|&c| const_name(c)).collect();
                format!("そうでない場合。ある実数 {} について", cs.join(", "))
            }
            Some(Split::ExcludedMiddle { .. }) if i == 1 => "そうでない場合。".to_string(),
            _ => String::new(),
        };
        let _ = writeln!(ctx.out, "{}【場合 {}】{}{}", indent, cp, extra, hs.join("、"));
        if k.is_closed(c) && k.branch(c).contradiction().is_none() && k.branch(c).children().is_empty() {
            let _ = writeln!(ctx.out, "{}  この場合は起こらない。", indent);
        }
        render_branch(ctx, c, need, depth + 1, &cp);
    }
    // 子から合流した事実など、まだ出していない必要な事実
    for f in &mine {
        ctx.emit(*f, &indent);
    }
}

/// 完全な証明文（または部分結果の報告）を生成する
pub fn render(k: &Kernel, concl: &Conclusion) -> String {
    if let Some(form)=k.range_form(){return render_range(k,form);}
    let mut roots = Vec::new();
    proof_roots(k, ROOT, &mut roots);
    let need = needed_facts(k, &roots);
    let mut ctx = Ctx { k, label: BTreeMap::new(), next: 1, out: String::new() };
    let _ = writeln!(ctx.out, "方程式: {}（任意の実数 x, y について）", fmt_equation(k));
    let _ = writeln!(ctx.out, "この主張を P(x, y) と書く。");
    ctx.label.insert(k.axiom(), 0);
    ctx.label.remove(&k.axiom());
    ctx.emit(k.axiom(), "");
    if concl.complete {
        let mut fams: Vec<String> = display_families(&concl.families)
            .into_iter()
            .filter(|f| !concl.add_families.iter().any(|a| subsumed_by_additive(f, a)))
            .map(fmt_family)
            .collect();
        fams.extend(concl.pw_families.iter().map(fmt_pw));
        fams.extend(concl.add_families.iter().map(fmt_add_family));
        if fams.is_empty() {
            let _ = writeln!(ctx.out, "\n【結論】解は存在しない。");
        } else {
            let _ = writeln!(ctx.out, "\n【結論】解は次のものに限る: {}", fams.join("、 "));
        }
    }
    let _ = writeln!(ctx.out, "\n【証明】");
    render_branch(&mut ctx, ROOT, &need, 0, "");
    if !concl.families.is_empty() || !concl.pw_families.is_empty() || !concl.add_families.is_empty() {
        let _ = writeln!(ctx.out, "\n【検算】");
        for fam in &concl.add_families {
            let _ = writeln!(ctx.out, "{}", additive_check(k, fam));
        }
        for fam in &concl.pw_families {
            let _ = writeln!(
                ctx.out,
                "{} は、x, y の符号と各 f の引数の範囲で場合を分けて代入すると、どの場合も両辺が一致する。",
                fmt_pw(fam)
            );
        }
        let n = Names::plain();
        for fam in display_families(&concl.families).into_iter().filter(|f| !concl.add_families.iter().any(|a| subsumed_by_additive(f, a))) {
            let (l, r) = substituted_sides(k, fam);
            let params = fam.params().len();
            let pn = |i: u32| if params == 1 { "c".to_string() } else { format!("c{}", i + 1) };
            let pf = |a: &Atom| match a {
                Atom::Var(i) if *i >= 2 => Some(pn(i - 2)),
                _ => None,
            };
            let np = Names { param: Some(&pf) };
            let _ = n;
            let _ = writeln!(
                ctx.out,
                "{} を代入すると 左辺 = {}、右辺 = {} で一致する。",
                fmt_family(fam),
                fmt_poly(&l, &np),
                fmt_poly(&r, &np)
            );
        }
    }
    // 使った補題の証明
    let mut lemmas: Vec<std::rc::Rc<Kernel>> = Vec::new();
    for f in &need {
        if let Rule::ImportLemma { lemma, .. } = k.fact(*f).rule() {
            if !lemmas.iter().any(|l| std::rc::Rc::ptr_eq(l, lemma)) {
                lemmas.push(lemma.clone());
            }
        }
    }
    for (i, l) in lemmas.iter().enumerate() {
        let _ = writeln!(ctx.out, "\n【補題 {}】", i + 1);
        let c = l.conclude();
        ctx.out.push_str(&render(l, &c));
    }
    ctx.out
}

/// 根で証明済みの事実（とその導出）を列挙する（部分結果・未解決の報告用）
pub fn render_facts(k: &Kernel, facts: &[Fact]) -> String {
    let need = needed_facts(k, facts);
    let mut ctx = Ctx { k, label: BTreeMap::new(), next: 1, out: String::new() };
    let _ = writeln!(ctx.out, "方程式: {}（任意の実数 x, y について）。この主張を P(x, y) と書く。", fmt_equation(k));
    for f in need {
        if k.fact(f).branch() == ROOT {
            ctx.emit(f, "");
        }
    }
    ctx.out
}

/// The theorem proves BOTH directions for a correlated family of cuts or a
/// free value at one point. It is not a list of independent interval choices.
pub fn fmt_range(form:&fe_kernel::RangeForm)->Vec<String>{
    use fe_kernel::RangeForm::*;
    match form {
        Mirror{roots,abs,..}=>roots.iter().map(|t|format!("f(t) = ({t})·t")).chain(abs.iter().map(|m|format!("f(t) = ({m})·|t|"))).collect(),
        Fibers{free:true,b,d,..}=>vec!["f(t) = 0".into(),format!("f(t) = ({})·t+C（C は任意の実数）",d/b)],
        ShiftPolar{roots,..}|Fibers{roots,..}=>roots.iter().map(|t|format!("f(t) = ({t})·t")).collect(),
        PowerShift{slopes,point,..}=>{
            let mut v:Vec<String>=match slopes {
                None=>vec!["f(t)=mt（m は任意の実数）".into()],
                Some(ms)=>ms.iter().map(|m|format!("f(t)=({m})·t")).collect(),
            };
            if let Some(c)=point {v.push(format!("f(0)={c}, f(t)=0 (t≠0)"))}
            v
        }
        RayQuotient{slopes,a,k,n,..}=>{
            let ms = match slopes {
                None => "任意の実数".to_owned(),
                Some(v) if v.len()==1 => return vec!["f(t) = 0".into()],
                Some(v) => v.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "),
            };
            vec![format!("f(t)=mt (t≠0), m は {ms}。f(0)=0 または ({a})c>0 を満たす実数 c（c^{}=m^{}/({k})）",n-1,n-1)]
        }
        RayDifference{m,kind,b,d,..}=>{
            use num_traits::Signed;
            let extra=if *kind==2 && b.is_positive() {"（ただし原点では任意の実数）".to_owned()}
                else if *kind==3 && d.is_positive() {format!("（ただし f(0)=c は ({b})c≥0 なら任意）")}
                else {String::new()};
            vec!["f(t) = 0".into(),format!("f(t) = ({m})·t{extra}")]
        }
        Polarized{roots,..}|ImagePencil{roots,..}|ImageGroup{roots,..}=>roots.iter().map(|(m,h)|format!("f(t) = ({m})·t+({h})")).collect(),
        GraphPair{roots,u,h:d,..}|Reciprocal{roots,u,d,..}=>roots.iter().map(|m|format!("f(t) = ({m})·(t−({u}))−({d})")).collect(),
        SquareCommute{roots,..}|ImagePivot{roots,..}|EvenShift{roots,..}|SquareShift{roots,..}|SlicePair{roots,..}|Character{roots,..}=>roots.iter().map(|t|format!("f(t) = ({t})·t")).collect(),
        Orbit{a,b,c,d,..}=>if b*c*c==a*a*d {vec!["f(t) = 0".into(),format!("f(t) = ({})·t",c/a)]}else{vec!["f(t) = 0".into()]},
        UpperRay {scale,..}=>vec![format!("f(t) = ({scale})·t (t∈I), −({scale})·t (t∉I)。I は R, [c,∞) (c≤0), (c,∞) (c<0) のいずれか")],
        Multiplier {a,b}=>vec!["f(t) = 0".into(),format!("f(t) = ({})·t+C (C は任意の実数)",b/a),
            format!("f(t) = ({})·t−({}) (t≠0), f(0) は任意の実数",b/a,a.recip())],
        Idempotent {a}=>vec!["f(t) = 0".into(),format!("f(t) = ({})·t",a.recip())],
    }
}

fn render_range(k:&Kernel,form:&fe_kernel::RangeForm)->String{
    use fe_kernel::RangeForm::*;
    let proof=match form {
        RayDifference{a,b,d,m,kind}=>{
            let (u,v)=match kind {0=>("t f(t)","t f(t)"),1=>("f(t)","f(t)"),2=>("f(t)²","f(t)²"),3=>("f(t²)","f(t²)"),_=>("t f(t)","f(a t²)")};
            format!("a={a}, b={b}, d={d}, m={m}, U(t)=b·{u}, V(t)=d·{v} とおく。変数の順を必要なら交換する。
各 x≠0 を固定するともう一変数の奇数次多項式は全射（非負半直線の型では正係数の偶数乗単項式が [0,∞) を走る）。従って
 f(a x²+U(t))=a x f(x)+V(t)   (x≠0, t∈R)。
元の x=0 の式はこの形の一部だけでもよい。c=f(0), g(x)=x f(x), 通常 T=R とし、U=b g, V=d f(a t²) の型だけ T=R∖{{0}} とする。基準 t₀ は通常 0、後者では 1。u=U(t₀), v=V(t₀) とする。
 (1) f(a x²+u)=a g(x)+v  (x≠0)。
出力が比例する型では V=mU。残る型では元の t=0 の式から f(a x²)=a g(x)+dc (x≠0)。従って t≠0 で V(t)=mU(t)+d²c、V(0)=dc。以後 T 内に限ればいずれも ΔV=mΔU。

H を T 上の U の値の差が生成する加法群とする。H=0 なら、T が原点を含まない型では全 x≠0 で g(x)=K が一定、K/(a x²)=aK+dc より K=c=0。通常の U=b g のとき原点以外 f=0 で、(1) または原式の x=0 から c=0。残る型では正の半直線で |f| が一定で |c| に等しく、(1) の左辺は x が大きいとき有界なので c=0。(1) で負側も零。
以下 H≠0。E(z)=f(z)−mz とおく。各 U(t)−u (t∈T) は E の半直線 (u,∞) 上の周期である（両端がこの範囲に入る場合）。和を正の移動から負の移動の順に実行すれば途中も範囲内なので、全 h∈H で f(z+h)=f(z)+mh が両端>u のとき成立。

【混合差分】十分大きな r,s に対し、ある非零定数 L で L(f(r)−f(s))∈H。さらにある非零整数 N で N H·H⊂H。実際、
・U=b g なら (1) より L=b/a。U=b f(t) または b f(t²) なら L=b で、(1) より ab(g(r)−g(s))∈H。いずれも非零有理数 B で BΔg∈H だから h,k∈H に対し大きい z で B[g(z+h+k)−g(z+h)−g(z+k)+g(z)]=2Bmhk∈H。分母を払う。
・U=b f(t)² なら同じ混合差分で 2bm²hk∈H。固定した 0≠p∈H について U(r+p)−U(r) から s での同じ差を引けば L=2bmp が使える。

そこで 0≠h∈NH とすれば hH⊂H。(1) から La(g(r)−g(s))∈H。r,s を共に h ずらして差を取ると
 La h [m(r−s)+f(r)−f(s)]∈H。
一方 hL(f(r)−f(s))∈H。a は有理数なので分母を払って引けば r−s の固定非零倍が H に属する。よって H=R。
従って E は (u,∞) で定数 C。(1) より a x(f(x)−mx)=C+mu−v。大きな x で左辺は a x C なので C=0、さらに全 x≠0 で f(x)=mx。

【逆と原点の検査】c=0 なら代入して成立。c≠0 なら異なる出力 V=d f(a t²), U=b g の型は元の t=0 の式が dc=0 を要求して不可。V=mU では左辺引数が零にならないことが必要十分。U=b g では元の x=0 で t=0 を取れることを検査済みなので不可。U=b f(t) では x≠0 のまま相殺可能。U=b f(t)² では b>0、U=b f(t²) では bc>0 かつ bm>0 の場合だけ相殺不能で、元の x=0 も成立。")}
        Polarized{a,h,c,..}=>format!("【移動の逆写像】変数交換を許し a={a}, h={h}, c={c} とし g=f−h とおく。
x≠0 で残る変数について奇数次の多項式は全射だから g(t+a xg(x))=g(t)+c x²（全 t）。x=0 でも自明。
D を g(t+u)−g(t)=F(u) が t に依存しない u の集合とする。移動の合成と逆から加法群で F は加法的。
F は c x² を全て取り、その差から全射。周期 p があれば 0,p,2p で g は等しく、移動量 a·2p g(2p) は a p g(p) の2倍だから 4cp²=2cp²、よって p=0。従って F は単射。
H(t)=F⁻¹(ct)/a は加法的で H(x²)=xg(x)。非零 u∈D を固定し H((2u)²)=4H(u²) より g(2u)=2g(u)、ゆえに g(0)=0。
差を取って 2H(xu)=xF(u)+u g(x)、よって g も加法的。今度は任意の u で 2H(xu)=xg(u)+u g(x)。
m=g(1) とすれば 2H(x)=mx+g(x)。従って δ(x)=g(x)−mx は δ(xu)=xδ(u)+uδ(x) を満たす。
g(aH(t))=ct と有理数倍の加法性から g(H(t))=(c/a)t。t=1 で m²=c/a、H(t)=mt+δ(t)/2 を代入して δ(δ(t))=−3mδ(t)。
両辺を t² で比較すると 2δ(t)²=0。従って f(t)=mt+h。逆にこの形で am²=c なら元の式を満たす。"),
        ShiftPolar{reverse:true,a,..}=>format!("【移動部分群の逆偏極】必要なら変数を交換し g={a}·f とおく。x=0 から g(0)=0。他方の変数について奇数次の多項式の全射性より
  g(t+x g(x))=g(t)+g(x²)  (t,x∈ℝ)。
H をすべての t で g(t+h)=g(t)+g(h) となる h の加法部分群、F=g|H とする。x g(x)∈H, F(x g(x))=g(x²)。特に正の引数での値は F(H) に属し、c=g(1)∈H, F(c)=c。
h∈H とすると (x+h)g(x+h) から x g(x) と h g(h) を引き T_x(h)=xF(h)+h g(x)∈H。x=1 のとき (1±h)² の差は 4h なので、両式の増分を引いて 2F(T_1(h))=4F(h)。よって S(h)=F(h)+ch は H に属し F(S(h))=2F(h)。
c≠0 の場合、T_c(h)−S(h)=(c−1)F(h)∈H。S(S(h))−3S(h)−(c−1)F(h)+2h=(c−1)(c−2)h∈H。また k=S(c)−2c=c(c−1) は F の核に入り、ck=S(k) も同様。よって (c−1)(c−2)T_x(c)−T_x(ck−2k)=c(c−1)(c−2)x∈H。c=1,2 の場合も S から F(H)⊂H、正の x で T_x(c)−c g(x)=cx∈H。いずれも H=ℝ。
このとき F は加法的で 2F(xy)=F(xF(y)+yF(x))（平方の式を偏極）。F(u)=0 なら F(uF(x))=2F(ux)。従って F(uS(x))=2F(ux)+F(ucx) である一方、2F(uS(x))=F(uF(S(x)))=2F(uF(x))=4F(ux)。ゆえに F(ucx)=0。c≠0 で F は非零だから u=0。単射性と F(xF(x))=F(x²) より F(x)=x。
c=0 の場合、F(H)⊂H で F²=2F（² は合成）。F(H) に非零 z があれば、任意の w∈F(H) で 2w²=wF(w)∈H。正の x では w=z+g(x), z, g(x) を使い 4z g(x)∈H、4T_x(z) から 8zx∈H。従って H=ℝ。
すると ℝ=U⊕V（U=ker F, V=F(ℝ)、x の V 成分は F(x)/2）。F(xF(x))=F(x²) より U,V の元の平方はいずれも U に属し、偏極により U は積に閉じる。正の v∈V を取り √v=u+w (u∈U,w∈V) とすると (v−u²−w²)²=4u²w²。展開して 2v(u²+w²)∈U。さらに (u²+w²) は非零で U の元。U は体である：1∈U、非零 b∈U に対して 1/b=p+q (p∈U,q∈V) と書けば 1/b=2p+b(q²−p²)∈U。よって v∈U となり矛盾。従って F(H)=0 であり g は正の半直線上零、H に非零元があればその整数倍の移動で全域零、なければ x g(x)=0 より同じ。両候補は代入で成立。"),
        ShiftPolar{a,..}=>format!("【移動部分群の偏極】必要なら変数を交換し g={a}·f とおく。x≠0 で残りの多項式は他方の変数について奇数次で全射なので
  g(t+g(x²))=g(t)+x g(x)  (t∈ℝ, x≠0)。
x と −x を比べると原点以外で奇関数。非零の移動量 h=g(x²) があれば t=0,−h から g(0)=0。なければ原点以外で g=0、原式の両変数を 0 とすると g(g(0))=g(0) より g(0)=0。従って上式は x=0 でも成立。
H をすべての t で g(t+h)=g(t)+g(h) となる h の加法部分群とする。奇性より g(ℝ)⊂H、また G=g∘g として G(x²)=x g(x)。特に x g(x)∈H。x+h と x でのこの積の差から h∈H なら T=x g(h)+h g(x)∈H。
c=g(1) とすると G(1)=c。h=c として xc+c g(x)∈H、一方 x を 1、h を g(x) として G(x)+c g(x)∈H。差を取ると xc∈H。
G も H の移動について加法的である。G((x+h)²)−G((x−h)²)=2T より、h∈H かつ xh∈H なら 2G(xh)=T。特に 2G(h)=g(h)+ch。
c=0 のとき z∈g(H) なら g(z)=z/2。そこで x=z, h=g(z) とすると zh∈H、ゆえに 2G(zh)=z g(h)+h g(z)=z²/2。一方 zh=G(z²)∈g(H) なので 2G(zh)=zh/2=z²/4。従って g(H)=0、G=0 から g=0。
c≠0 なら H=ℝ。2G(x²)=g(x²)+cx² より D(x)=g(x)−cx は加法的で D(x²)=2xD(x)、偏極して積の微分則を満たす。2G(x)=g(x)+cx に代入し x=1 での式の x 倍を引けば 2D(D(x))+(4c−1)D(x)=0。x² での式から 2x 倍を引き 4D(x)²=0。従って g(x)=cx、G(1)=c より c=1。両候補とも原式に代入して成立する。"),
        Mirror{b,d,mixed,product,..}=>{
            let w=if *product {"f(x)"} else {"x"};
            let origin=if *product {"x=0 で U(0)+bc f(y)=0 が全 y で成立するので c=0。"}
                else {"U が f の値を含む場合 x=0 で U(0)=0 より c=0。U=a x^j（j は正の偶数）の場合、c≠0 なら a x^(j−1)=−bc の非零実根をとり y=0 とすると V(x)=0 となり矛盾。"};
            let cases=if *mixed {"V=k x^p f(x)^q（p,q は正の奇数）。U は偶数乗の非零倍またはその非零倍に f を施したものの非零倍。従って V は偶関数で f は奇関数。全 t で f(ht)=f(t) なら U(hx) は U(x) と同じか h の冪倍なので V(hx)=V(x)。よって h^p=1 で h=1、単射。"}
                else {"V=k x^n（n は正の偶数）。全 t で f(ht)=f(t) なら f(U(hx))=f(U(x))（U は x と f(x) の単項式、または f(l x^j) の定数倍）なので h^n=1。ゆえに単射か偶関数である。
単射なら U が x の偶数乗またはその定数倍に f を施した型では (x,y) と (−x,−y) から W(x)f(y)=W(−x)f(−y)。従って f(−y)/f(y) は非零 y で一定で、単射性より −1。U=a x^j f(x)^s（s>0）なら U(−x)=U(x) から |f(−x)|=|f(x)| となり同じ結論。
偶関数の場合、等値なら絶対値が等しい。U に x の奇数乗が掛かる型では W=f(x) なので ±x での左辺引数の絶対値が一致せず矛盾。同様に U が偶関数で W=x でも矛盾。従って W=f(x)、U は偶関数。像 S は k の符号の半直線を含む。x=1/d の式 f(A+Hz)=B+z（z∈S、A=U(1/d), H=bW(1/d)≠0, B=V(1/d)）と偶性により、十分遠方で f(t)=m|t|+s、m は k と同符号。大きい正の x で U(x) は次数 2 以上の非定数多項式となる。任意の y を固定すると U(x)+b f(x)f(y) の符号はやがて U(x) の符号 ε と同じ。y=0 の式との差から y≠0 で mεb(mx+s)f(y)=m|d|x|y|+s。x の係数比較より f(y) は |y| の定数倍、遠方と比べ f(y)=m|y|、s=0。元の式で y の絶対値を大きくして m²=|d/b|。逆に U=u|x|^j となるので j=n、m|u|=k、u と b が同符号が必要十分。"};
            format!("【積の等値類と像の反転】変数交換を許し f(U(x)+b W(x)f(y))=V(x)+f(dxy)、W(x)={w}, b={b}, d={d}。定数解は V が恒等的に零になる場合のみで直接検算した。
非定数とし c=f(0)。f(u)=f(v) は任意の r=dx に対し f(ru)=f(rv) を導くので c の逆像は原点のみ、非零点の衝突は倍率 h=u/v による全域での不変性を導く。{origin} よって非零点の値は非零。y=0 より f(U(x))=V(x)。
{cases}
奇関数かつ単射の場合、像 S は原点対称。x=1/d で A=U(1/d), H=bW(1/d)≠0, B=V(1/d) とおくと f(A+Hz)=B+z（z∈S）。ゆえに S+B⊂S、対称性から S−B⊂S。−B を代入して A=HB、次に z−B を代入して f(Hz)=z。z=f(y) と単射性から f(y)=y/H。傾き m は W=x なら m=d/b、W=f(x) なら m²=d/b。全候補直線を原式に代入して一致するものだけを残した。")
        },
        Fibers{a,b,d,p,..}=>format!("【積の等値類と零点】必要なら変数を交換し
 f(x^p(ax+b f(y)))=V(x)+f(d x^p y), p={p}, a={a}, b={b}, d={d} と書く。c=f(0) とすると V(0)=0。V は非零倍率を除き x の正整数乗、f(非零定数×x の正整数乗) の正整数乗、または x^p f(x)。よって定数解なら零に限る。
非定数とする。f(u)=f(v) なら p は奇数なので全ての実数 r=d x^p で f(ru)=f(rv)。よって f(t)=c なら t=0。非零点同士の一致は倍率 h≠0 で全ての t に対し f(ht)=f(t) となることを意味する。
c=0 なら y=0 より V(x)=f(a x^(p+1))。非零 y に対し x=−b f(y)/a≠0 と置くと左辺は零。x を hx に変えても右辺は不変なので左辺の引数は再び零、従って h=1。よって単射。(-x,-y) と (x,y) の比較で f は奇関数。先の零点で f(d x^p y)=−f(a x^(p+1)) より b f(y)=d y。
c≠0 なら z=−bc/a≠0 として y=0 で V(z)=0。V(0)=V(z)=0 から V(x)=k x^p f(x) に限り f(z)=0。非零の零点 t は y=0 より t^p(at+bc)=0 を満たし z に限る。よって hz=z、再び単射。x=z の式から b(f(y)−c)=d y。代入して x^(p+1) と x^p の係数を比較すると a=k=d が必要十分。
零関数と原点を通る候補直線は直接代入して恒等式になるものだけを残した。"),
        ImagePencil{p,r,d,..}=>format!("【像の一次係数】変数を必要に応じ交換し Y を一変数の奇数次多項式の値とする。Y は全実数を動く。
 f(U(x)+W(x)f(Y))=V(x)+dx f(Y), W(x)=px+r f(x), p={p}, r={r}, d={d}。
S=f(R) を T_x(s)=V(x)+dxs (x≠0) は自身の中へ写す。傾き −1 の対合で平行移動を挟むと逆移動。各 T_x に逆傾きの写像を合成すると平行移動なので逆写像も使える。
非自明な平行移動があれば全倍率で共役して S=R。なければ交換子は恒等、全てが対合の固定点 c を固定する。よって V(x)=c(1−dx) (x≠0)、c 中心の全倍率が作用するため S は一点、R または R から c を除いた集合。
定数でなければ各 x≠0 で W(x)≠0。S が一点欠けても f は U(x)+W(x)S 上で傾き dx/W(x) のアフィン関数。これらは無限点で重なるから同じ直線 mt+h であり m≠0, mW(x)=dx。
一点欠ける場合は矛盾する。V が偶関数または定符号の型なら c=0 で原点外で V=0 だが、x または f(x) の偶数乗、f(x の偶数乗) の非零倍はいずれも高々一点を除き直線の f では恒等的に消えない。V が x f(x) の非零倍なら二次の係数が消えない。残る U,V がともに f(x) の非零倍の型では、V(x)=c(1−dx) から原点外で直線、c≠0。従って例外点は 0 だけで全ての x≠0 で U(x)+cW(x)=0 が必要だが、W(x)=dx/m に対し U の切片は非零で矛盾。
ゆえに非定数なら全射で全域で直線。m(p+rm)=d, mrh=0。定数 m=0 も含め、残りの条件は m(U(x)+W(x)h)+h=V(x)+dxh（f を直線で置換）。m≠0,r≠0 なら h=0。それ以外は差の x の係数または固定点での評価から非零な高々二次の式で h を絞る。全係数が消える候補だけを残したので逆も成立。"),
        ImageGroup{b,d,..}=>format!("変数を必要に応じて交換し、奇数次多項式 Y の全射性から
 f(U(x)+b f(xY))=V(x)+d x f(Y) （b={b}, d={d}）を考える。
像 S は各 x≠0 で T_x(s)=V(x)+dxs により自身に写る。傾き −1 の写像は対合。従って傾き 1 の合成（平行移動）はこの対合で挟めば逆も使える。各 T_x に逆傾きの写像を合成すると平行移動なので T_x の逆も使える。
非自明な平行移動があれば T_x による共役ですべての平行移動が得られ S=R。なければ交換子は恒等、従って全てが傾き −1 の写像の唯一の固定点 c を固定する。よって V(x)=c(1−dx) (x≠0)、S は一点、R、または R から c を除いた集合。
最後の可能性を排除する。V が偶関数または定符号なら c=0。従って V が非零係数倍の x の偶数乗なら矛盾、f(x) の偶数乗なら像は有限。V が f(x の偶数乗) の非零倍なら正半軸で f=0。f(z)=f(w) なら Y=z/x,w/x の比較で f(z/x)=f(w/x) (x≠0) だから負半軸でも一定。残る V=k x f(x) では f(x)=c(1/x−d)/k、c=0 なら像は有限、そうでなければ x≠0 だけで一点を除く全てを取る。像が一点欠けるなら f(0) も非零の引数で取るが、上の比較から定数になり矛盾。
全射なら x=1 で f(U(1)+bs)=V(1)+ds が任意の s で成立。従って定数も含め f(t)=mt+h, m=0 または d/b のみ。代入すると Y の項は消え、m(U(x)+bh)+h−V(x)−dxh=0。各傾きで x=0,1,−1,2 での値または x の各係数のうち非零の高々二次式となるものの全実根に h を絞り、x の全係数が消えるものだけを残した。逆もこの恒等式から従う。"),
        GraphPair{a,b,c,d,u,h,..}=>format!("独立な変数の奇数次多項式 X,Y はそれぞれ全射。u={u}, h={h} とし、G(t)=f(t+u)+h とおく。
x=X−u, y=Y−u とすれば a={a}, b={b}, c={c}, d={d} として
G(a xG(y)+b yG(x))=cxy+d G(x)G(y)。
よってグラフ上の点は積 (x,p)★(y,q)=(a xq+b py, cxy+d pq) で閉じる。
任意のグラフ上の点 A=(x,p), B=(y,q), C=(z,r), D=(w,s) を取る。Δ=xs−wp とすると
(A★B)★(C★D) と (D★B)★(C★A) の第1成分の差は展開して d(a²−b²)qrΔ=0。
従って関数の一価性から第2成分の差 cΔ[(a²−d²)qz−(b²−d²)yr] も 0。
もし Δ≠0 の A,D があれば、c≠0 なので角括弧は全ての B,C で 0。
A,D が平面の基底であり、角括弧は B,C の双線形形式なので平面全体で 0。
これは a²−d², b²−d² の少なくとも一方が非零であることに反する。
従って常に Δ=0。w=1 とすれば G(x)=mx, m=G(1)。
【検算】代入して (a+b−d)m²=c が必要十分。従って f(t)=m(t−u)−h で全て。"),
        Reciprocal{a,b,k,u,d,..}=>format!("それぞれ別の変数の奇数次多項式は全射なので、その値 X,Y は独立に動く。
a={a}, b={b}, k={k}, u={u}, d={d}。G(t)=f(t+u)+d, x=X−u, y=Y−u とおくと
G(kG(x)G(y))=a xG(y)+b yG(x)。以下 G が零関数でないとする。
a≠b なら交換して引くと xG(y)=yG(x) だから G(x)=xG(1)。
a=b なら s=2a≠0, g(t)=G(t/s), c=ks とおく。
P(x,y): g(cg(x)g(y))=(xg(y)+yg(x))/2。
対角で g(cg(x)²)=xg(x)。特に x=0 で零点が存在する。零点 z を P(z,y) に代入すれば g(0)=zg(y)/2。z≠0 なら定数で零点を持ち矛盾。従って零点は 0 のみ。
非零 x に対して h(x)=x/g(x) と定義する。非零 x,y では P の左辺が非零だから h(x)+h(y)≠0 で
h(cg(x)g(y))=2c/(h(x)+h(y))。
ここで T(x)=cg(x)² とすると h(T(x))=c/h(x)。対角式より g(T(x))g(T(1/x))=g(x)g(1/x)。
従って上式を (x,1/x) と (T(x),T(1/x)) で比較し、r=h(x), t=h(1/x) と書けば
r+t=c/r+c/t。r+t≠0 なので rt=c。つまり g(x)g(1/x)=1/c。
そこで z=cg(x)g(y) なら 1/z=cg(1/x)g(1/y)。p=h(x), q=h(y) として
c=h(z)h(1/z)=[2c/(p+q)]·[2c/(c/p+c/q)]。整理して (p−q)²=0。
よって h は一定、g(0)=0 と合わせて G も原点を通る直線となる。
【検算】G(x)=mx を代入すると m(km²−a−b)=0 が必要十分。従って f(t)=m(t−u)−d で列挙は尽くされる。"),
        SquareCommute{b,k,ratio,..}=>format!("独立な奇数次一変数多項式は全射なので各々を X,Y と置く。b={b}, k={k}, L={ratio}≥1 として
f(bXf(X)+(b²/k)f(X)f(Y))=Lb f(X)²+f(kXY)。
x=kX, y=kY, g(x)=b f(x/k) により P(x,y): g(g(x)(x+g(y)))=L g(x)²+g(xy)。
c=g(0) とする。P(−c,0) より g(−c)=0。もし非零の零点 r があれば P(r,y) より g(ry)=c で定数、従って零関数。以下は非零解だから c=0 で零点は 0 のみ。
g(u)=g(v), u≠0 なら P(z,u),P(z,v) より λ=v/u として全ての z で g(λz)=g(z)。y≠0, x=−g(y) とすると P(x,y) の左辺は 0 で、P(λx,y) でも右辺が同じ。従って g(x)(λx+g(y))=0 で λ=1。ゆえに単射。
d=g(1) とおく。P(x,0) は g(xg(x))=Lg(x)² を与え、特に g(d)=Ld²。x≠0 で P(1,xg(x)) と P(x,d/x) の右辺が共に Ld²+Lg(x)² だから
d(1+Lg(x)²)=g(x)(x+g(d/x))。
x=d で 0=1−2Ld²+L³d⁴=(1−Ld²)²+L²(L−1)d⁴。したがって L=1, d²=1 が必要。
u=g(x), v=g(d/x) とすると v=d/u+du−x。同じ式で x を d/x に替えれば u=d/v+dv−d/x、ゆえに 1/v=du−v+1/x=x+1/x−d/u。両式を掛けて分母を払うと (u−dx)((ux−d)²+u²)=0。第2因子は正で g(x)=dx。
【検算】零関数は常に成立。L=1 のとき g(x)=±x はどちらも両辺が x²±xy。よって f(X)=±(k/b)X。"),
        ImagePivot{a,k,swapped,..}=>format!("{}a={a}, k={k}, t=1/k とおく。原式は
f(a f(x)(f(x)+f(y))+U)=k x f(x)+f(kxy)+V。
U,V は x,y,f(x),f(y) の多項式で、各項に f(x) を含み、x=0,t,−t または y=0,t なら消える（展開で照合）。
c=f(0) とおく。y=0 より f(a f(x)(f(x)+c))=k x f(x)+c。よって非零の同じ値を取る入力は一致する。もし c≠0 なら x=0 より f(a c(c+f(y)))=c=f(0)、従って全ての y で f(y)=−c となり矛盾。ゆえに c=0。
非零の零点 x があれば U=V=0 で f(kxy)=0 となり零関数。以下は単射で d=f(t)≠0。y=t, x=−t とすると f(a f(−t)(f(−t)+d))=0 より f(−t)=−d。
x=t では f(ad(d+f(y)))=d+f(y)。ここで y を −y に替え、x=−t の式 f(ad(d−f(y)))=d+f(−y) と比べると、単射より f は奇関数。像 S は d の加算で閉じ、奇性で減算でも閉じる。従って d+S=S で、全ての u∈S について f(ad u)=u。u=f(x) として単射より x=ad f(x)。特に t=ad²。よって f(x)=m x, m²=k/a。
【検算】零関数は成立。非零候補は指定の平方条件により主項が消え、残りは mU=V。各候補について f(x)=mx, f(y)=my を代入し全係数が一致するものだけを結論に含めた。", if *swapped {"x,y を交換し、"} else {""}),
        RayQuotient{h,a,k,b,n,..}=>format!("独立な奇数次一変数多項式はそれぞれ全射なので変数を取り直す。h={h}, a={a}, k={k}, b={b}, n={n} として
f(h x^n+a f(k y^n))=h x^(n−1) f(x)+b f(y)^n。
x と −x の比較から f は原点以外で奇。c=f(0), L=k/h, F(t)=f(t+ac)−b c^n とおく。
y=0 より F(h x^n)=h x^(n−1) f(x)。従って F(0)=0。s=h y^n>0 とすると、任意の t≥0 で
F(t+D(s))=F(t)+B(s),  D(s)=a(f(Ls)−c),  B(s)=(b/h) F(s)^n/s^(n−1)−b c^n。
すべての D(s) が零なら f は正の半直線で定数（L<0 なら奇性を使う）。すると F(t) も十分大きな t で定数。一方 F(h x^n)=h x^(n−1) f(x) よりその正半直線の定数は零で、c も零。

そうでなければ d=|D(s₀)|>0 を一つ取る。負の移動なら始点を t+d として逆に読み、ある E で F(t+d)=F(t)+E (t≥0)。
十分大きい固定した s について δ と |L|δ が共に d の正整数倍となる δ>0 を選べる（L は非零有理数）。j=0,1,… として F(s+jδ) は j の一次式（定数を含む）。f(|L|(s+jδ))=F(|L|(s+jδ)−ac)+b c^n も同様だから、奇性より D(s+jδ) も一次式。
D の隣接する三項では両端の和が中央の二倍なので B も同じ関係を満たす。実際、二回ずつの移動を十分大きい同じ始点から行い、途中の引数を非負に保てばよい。ゆえに B(s+jδ) も j の一次式。
よって (F(s)+jδE/d)^n=(h/b)(B(s+jδ)+b c^n)(s+jδ)^(n−1) は無限個の j で成立する多項式恒等式。j=−s/δ を代入して F(s)=sE/d。d による移動で全 s≥0 に戻せる。従って m=E/d として f(x)=mx (x≠0)。

【検算】y≠0 と y=0 のそれぞれで十分大きい x を入れれば ak m²=b m^n, amc=b c^n が必要。前者から m=0 または m^(n−2)=ak/b。c=0 ならこれだけで原式が恒等的に成立する。
c≠0 なら m≠0, c^(n−1)=m^(n−1)/k。ac<0 では y=0, h x^n=−ac で左辺 c に対して右辺零となり不可。ac>0 なら amk>0 でもあり、左辺の引数は y=0 でも y≠0 でも常に正。従って上の二等式により原式は成立する。"),
        PowerShift{a,b,k,n,..}=>format!("【偶数冪の逆移動】変数交換を許し f(P+a f(k x^n))=f(P)+b f(x)^n、a={a}, b={b}, k={k}, n={n}。x≠0 を固定すると P は他変数について奇数次なので任意の t を取る。
原点以外で恒等的に零なら c=f(0)≠0 が可能なのは P(0,y) が恒等的に零で bc^(n−1)=−1 のときに限る。実際、非定数なら 0, −ac 以外の値を取って矛盾し、定数なら定数項がないので零。逆も代入で成立。
以下、非零点で非零値を取るとする。g=a f とし H を g(k x^n) (x≠0) で生成される加法群とする。移動の合成と逆により g(t+h)=g(t)+T(h) (h∈H) で T は非零加法写像。±x 比較で g(x)²=g(−x)²。T(h)≠0 とし x+h で比較すると (g(x)+T(h))²=(g(−x)−T(h))²、従って g は奇関数で g(0)=0。よって H は像全体で生成され、T=g|H。
G=g∘g も H に沿って加法的で G(k x^n)=b a^(1−n)g(x)^n。従って適当な符号を掛けた G は正の半直線上で非負、負の半直線上で非正。H が稠密でなければ H=dZ (d>0、正元の下限を取る)。g(d)=md (m は非零整数) なので G(d)=m²d。k x₁^n, k x₂^n を k と同符号の ±d, ±2d に取ると有理数 g(x₂)/g(x₁) の n 乗が 2 となり矛盾。
ゆえに H は稠密。G|H は符号を調整すれば単調かつ加法的なので G(h)=λh（固定した正元と h の整数倍を比較）。任意の実数 u を H の点で上下から挟み、差の符号と移動式を使えば G(u)=λu。λ≠0。従って g(x)²=Cx²。g(x+h)² から g(x)² と g(h)² を引くと g(x)g(h)=Cxh なので f(x)=mx。代入して akm²=bm^n が必要十分。"),
        EvenShift{a,b,k,n,..}=>format!("独立な奇数次多項式の場合は全射性で変数を取り直す。積を含む切片の場合、y≠0 でのみ他変数の奇数次多項式が全射となるので、まず下式を y≠0 に限る。この場合 b≠−1 かつ y=0 で基点は零なので、原点以外で零なら f(0)=0。非自明なら次段の D の生成元は y≠0 に限ってよい。周期の比較で除く y=0,−p に対応する差は高々二値で、任意の非零 t の正整数倍を選んで避ければ T(t)=0 となる。半直線上の零も原点以外で十分。従って周期はなく、±y の平方比較は y=0 で自明なので奇性を得る。これで y=0 でも下式が成立し、以下の全域の場合に帰着する。
a={a}, b={b}, k={k}, n={n} とすると f(x+a f(y)^n)=f(x)+b f(k y^n)。以下、零関数でないとする。

D を a f(y)^n 全体で生成される非自明な加法群とする。平行移動の合成・逆から、t∈D に対し f(x+t)=f(x)+T(t) となる加法写像 T:D→R がある。特に T(a f(y)^n)=b f(k y^n)。
もし非零周期 p があれば、y と y+p で比較して f(k(y+p)^n)=f(k y^n)。引数の差は奇数次多項式で全射だから、任意の t∈D を差に取れて T(t)=0。すると f は k y^n が走る半直線上で零。周期 p で全点をそこに移せるので矛盾。従って T は単射である。

±y の比較で f(y)^n=f(−y)^n。非零 t∈D を固定し y+t に同じ関係を使うと (f(y)+T(t))²=(f(−y)−T(t))²（n は偶数）。元の平方の等式を引けば f は奇関数。特に f|D=T。
そこで T(h(u))=b f(u) で h:R→D を定義できる。実際 h(k y^n)=a f(y)^n であり、残る半直線は奇性で補える。単射性から h も奇関数。b の正の分母を m とすると、t∈mD に対して bt∈D なので h(u+t)=h(u)+bt。

D は稠密である。そうでなければ D=dZ (d>0) となる（正元の下限が零なら整数倍で稠密、正なら差を取ると下限が最小元）。k と同符号の e=±md を取り、k y₁^n=e, k y₂^n=2e とする。h(e)=be, h(2e)=2be より (f(y₂)/f(y₁))^n=2。一方 b f(yᵢ)∈T(D)=T(d)Z なのでこの比は有理数で矛盾（素因数 2 の指数を比較）。

正の u に対し h(u) は ak と同符号か零。正の t∈mD で h(t)=bt だから b も ak と同符号。従って h(u)/b は u と同符号か零。任意の u を mD の点 r<u<s で挟み、u−r と u−s に適用すると r≤h(u)/b≤s。稠密性から h(u)=bu。よって D=R で f は加法的、a f(y)^n=bk y^n。
c=f(1) とすれば f(y)²=c²y²。y+1 でも比較して f(y)=cy（c≠0）。従って c^n=bk/a を満たす実数が非零の傾きの候補のすべて。右辺が負なら候補なし、正なら有理数の正根を厳密に確認した場合だけこの規則を使い、その正負を列挙する。
【検算】零関数および列挙した直線を原式全体に代入し恒等的に成立することを確認した。"),
        SquareShift{a,b,k,..}=>format!("独立な奇数次の一変数多項式はそれぞれ全射なので変数を取り直す。
a={a}, b={b}, k={k} とすると f(x+a f(k y²))=f(x)+b y f(y)。
g(x)=ak f(x/k), β=b/k≠0 と置けば g(x+g(y²))=g(x)+β y g(y)。
±y の比較で非零点では奇関数。p=g(0) は周期なので g(p)=g(−p)=p より p=0。

D を g の値で生成する加法群とする。奇性より g(y²) とその負で生成できる。従って t∈D なら g(x+t)=g(x)+g(t)（平行移動の増分を x=0 で評価）。
V=span_Q D 上に g|D を有理線形に延長した作用素を T とする。実際 n v∈D となる正整数 n で T(v)=g(nv)/n とすれば加法性から選び方によらず、T(V)⊂V。V 全体で g=T とはまだ仮定しない。
T(g(y²))=β y g(y) より y g(y)∈V。t∈D と任意の x で y=x±t の差を取ると
T(g((x+t)²)−g((x−t)²))=2β(xT(t)+t g(x))。
xt∈D なら左辺は 4T²(xt)。特に c=g(1) として x=1 を用い、有理線形に延長すると
2T²(t)=β(T(t)+ct) (t∈V)。
従って cV⊂V で T は c 倍と可換。x,t,xt∈V なら共通の整数倍で x,t,xt を D に入れられるので、上の差の式を整数倍した二変数に適用して割ると
T(xt)+cxt=xT(t)+tT(x)  …(＊)。

任意の t∈V で s=T(t) と置く。整数倍で D に戻せば ts∈V。よって sT(s)=β(s²+cts)/2∈V から s²∈V。
c=0 なら T(s)=βs/2 だが (＊) より T(s²)=βs²。作用素の二次式から s=0。すると β y g(y)=0 で零解になる。
c≠0 なら (＊) より tT(s)=T(ts)+cts−s²∈V、ゆえに ct²∈V。平方差を使うと cVV⊂V、従って W=cV は積で閉じ、T と c 倍でも閉じる。
W 上で δ=T−cI とすると (＊) は積の微分則で、δ²=(β/2−2c)δ+(βc−c²)I。δ²(u²) を微分則とこの式で計算し比較すると 2δ(u)²=(βc−c²)u²。同じ式を u² に使い δ(u²)=2uδ(u) を代入すると、非零 u∈W で βc=c²（c²∈W なので存在）。よって c=β、δ=0。T が c 倍と可換なので V 全体で T=cI。
最後に y∈R に対し β y g(y)=g(g(y²))∈D。特に t∈D では β²t²∈D、偏極により 2β²t g(x)∈D。差の式の左辺も D に入るので 2β²xt+2βt g(x)∈D。正整数 N を N/β が整数となるように取ると、後項の N 倍は D に入る。従って 2Nβ²xt∈D。t=c≠0 を固定し x を動かせば D=R。よって g(x)=βx。
【検算】元に戻した零解と傾き b/(ak) の直線をそれぞれ原式全体に代入し恒等的に成立することを確認した。"),
        SlicePair{a,b,k,t,swapped,..}=>format!("{}t={t}, a={a}, b={b}, k={k}, d=a²/b, c=f(t), H(u)=au+bf(u) とする。原式で y=t とした式と x=t とした式は順に\nf(cH(u))=kf(u),   f(H(t)f(u))=dcu+(k−dt)f(u)。\nH(u)=H(v) なら第1式と k≠0 より f(u)=f(v)、さらに a≠0 より u=v。従って H は単射。両式を用いると H(cH(u)) と H(H(t)f(u)) はともに a²cu+(abc+bk)f(u)。単射性から cH(u)=H(t)f(u)、すなわち cu=tf(u)。t≠0 より f(u)=mu。\n第1式に戻すと m=0 または bm²+am=k/t。判別式 a²+4bk/t と二次の公式から上記の候補を得る。\n【検算】候補を各々、切片だけでなく元の二変数方程式全体へ代入し、多項式の両辺が一致することを確認した。",if *swapped{"x と y を交換してから、"}else{""}),
        Character{a,d,b,c,..}=>format!("独立な奇数次の一変数多項式は各々全射なので変数を取り直す。A={a}, D={d}, B={b}, C={c} として f(A f(x)f(y)+D f(xy))=Bxy+C f(xy)。y=1 で B≠0 より f は単射。従って (x,y) と (xy,1) の比較で f(x)f(y)=s f(xy), s=f(1)≠0（s=0 なら零関数）。\nm=f/s は乗法的で m(1)=1。H(x)=Bx+Cs m(x)=s m((A s²+D s)m(x)) は定数倍の乗法的関数なので H(x)²=H(1)H(x²)。展開すると BCs(x−m(x))²=0。よって f(x)=sx。\n【検算】代入すると A s³+D s²−Cs−B=0 が必要十分。上記の最初の傾きを t とすれば (s−t)(A s²+(D+At)s+(D+At)t−C) に分解でき、二次の公式で重複を除いた実根は上記の通り。"),
        Orbit{p,r,a,b,c,d}=>format!("必要なら変数を交換し、独立な奇数次多項式を y と取り直す。p={p} は奇数、r={r} は p 未満の偶数。A={a}, B={b}, C={c}, D={d}。式は f(x^r f(x)(A x^(p−r)+B f(y)))=f(C x^(p+1))+f(D x^(r+1)y)。定数解は零。非定数なら x≠0 で f(x)=0 は右辺が全ての y で一定になるので不可。z=f(0)≠0 とすると y=0, A x^(p−r)=−Bz と選べて f(C x^(p+1))=0、矛盾。\nf(u)=f(v) なら各 x で f(D x^(r+1)u)=f(D x^(r+1)v)、従って全倍率で等しい。非零の u,v について h=v/u とすると f(ht)=f(t) が全 t で成立。x を hx に替えても右辺は変わらない。y=1, A x^(p−r)=−B f(1) とすれば左は f(0) で、変更後の引数も 0。従って h^(p−r)=1 で h=1。単射性が従う。y=0 に戻すと A x^p f(x)=C x^(p+1) なので f(x)=Cx/A。\n【検算】零は常に成立。直線は B (C/A)²=D のとき、かつそのときに限り成立。"),
        UpperRay{scale,power,shift}=>format!("g=f/({scale}), A={shift}>0, n={power} とおく。式は g(g(P)+A g(x)^n)=g(P)+A x^n の形（必要なら変数交換）。x≠0 を固定すると P はもう一方の変数について奇数次で、最高次係数は非零なので全射。\nI=g(R) とする。任意の v∈I と x≠0 について g(v+A g(x)^n)=v+A x^n。従って (v,∞)⊂I。x を固定し v をこの半直線上で動かすと、十分大きな t で g(t)=t+A(x^n−g(x)^n)。半直線同士は重なるから切片 C は全ての x≠0 で共通。大きな x について C=A(x^n−(x+C)^n) となり、n≥2 の係数比較で C=0。従って x≠0 で g(x)=±x、また g は各 (v,∞) 上で恒等。x=0 の原式で g(0)≠0 なら左辺の引数は g(P) より大きく、恒等性に矛盾。従って g(0)=0。正の入力は固定され、負の出力は同じ負の入力からしか来ない。よって I の全点が固定され、外では符号が反転する。\n【検算】列挙した各 I は 0 を含む上方閉集合。g(P)∈I、g(x)^n=x^n なので外側の引数は I に属し、原式に一致。"),
        Multiplier{a,b}=>format!("独立な奇数次多項式を各変数として取り直し、g=({a})f, b={b} とする。すると g(x(1+g(y)))=g(x)+bxg(y)。従って g(x)−bx は倍率 1+g(y) で不変。倍率 0 があれば g(x)=bx+C。そうでなければ倍率が生成する乗法群 H 上の作用でも不変。H={{1}} なら g=0。以下 h₀∈H, h₀≠1 とする。\n任意の r≠0 に対し x=r/b とおくと、Tᵣ(h)=1+g(hx)=rh+1+g(x)−r は H を H に写す。この差から H−H に r(h₀−1) が含まれ、H−H=R。H+t⊂H なら反射 T₋₁ で共役して H−t⊂H、従って t は周期。非零周期があれば t(H−H)=R も周期となり 0∉H に矛盾。従って H に入る平行移動は恒等のみ。Tᵣ と T₁/ᵣ の合成は恒等なので Tᵣ は H 上全単射。同じ傾きの自己同型は互いの逆との合成が平行移動なので一意。従って Tᵣ は h↦h₀h と可換で切片は 0。ゆえに x≠0 で g(x)=bx−1。\n【検算】零関数と直線は直接成立。最後の族も倍率が非零なら入力の零・非零が変わらず、倍率が 0 なら g(0)=−1 で直線に帰着する。"),
        Idempotent{a}=>format!("独立な奇数次多項式を各変数として取り直し g=({a})f とおく。P(x,y): g(g(x)+xg(y))=g(x)+g(xy)。従って g(u)=g(v) なら任意の x で g(xu)=g(xv)。定数解は零。非定数なら g(u)=g(0) は u=0 に限る。\ns=g(1), b=g(−1), z=g(0) とする。P(1,y) より s+g(y) は固定点。P(−1,−1) で z=b+s だから g(z)=z=g(0)、従って z=0。P(x,0) は g(g(x))=g(x) を与える。g(h)=s なら P(h,−1) で g(s−hs)=s+g(−h)=s+b=0。s≠0 なので h=1。任意の u≠0 で g(u)=g(g(u)) を倍率 1/g(u) で移すと g(u/g(u))=s。よって u=g(u)。\n【検算】g=0 と g(t)=t は共に P を満たす。"),
    };
    format!("方程式: {}（任意の実数 x, y について）\n【結論】{}\n【証明】{}\n",fmt_equation(k),match form {Mirror{roots,abs:None,..} if roots.is_empty()=>"解なし".to_string(),Fibers{roots,..} if roots.is_empty()=>"解なし".to_string(),Polarized{roots,..}|ImagePencil{roots,..}|ImageGroup{roots,..} if roots.is_empty()=>"解なし".to_string(),GraphPair{roots,..} if roots.is_empty()=>"解なし".to_string(),_=>fmt_range(form).join("、 ")},proof)
}
