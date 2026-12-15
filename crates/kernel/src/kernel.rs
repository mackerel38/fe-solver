//! 検証核の本体: 証明済みの事実 (`Fact`) はこのモジュールの推論規則だけが作れる。
//!
//! # 強制の仕組み
//! - `Fact` のフィールドは非公開で、公開コンストラクタはない。クレート外（探索部）からは
//!   `Kernel` の推論規則メソッドの戻り値としてしか `Fact` を得られない（Rust のモジュール可視性で強制）。
//! - 事実の内容（節）は `Kernel` の非公開フィールドに保存され、外部へは `&` 参照（読み取り専用）でしか渡さない。
//! - 各 `Fact` は作った `Kernel` の id を持ち、別の `Kernel` の事実を混ぜると拒否する。
//! - このクレートは `#![forbid(unsafe_code)]`。探索部のクレートも同様に unsafe を禁止している。
//!
//! # 論理
//! 未知関数 f: R → R が「与えられた方程式（公理）」を満たすとする。証明は場合分けの木で、
//! 各ノード（枝, branch）は仮定（場合分けで加わった節）と、その枝で導入された定数を持つ。
//! 枝 b の事実は「公理と、根から b までのすべての仮定のもとで成り立つ節」である。
//! 祖先の枝の事実は子孫の枝でも使える。場合分けは常に網羅的なので、
//! 「すべての葉が矛盾で閉じるか、解の形が決まっている」なら、解はそれらの形に限られる。
//!
//! 定数 (`Const`) は場合分け（排中律）で導入され、導入した枝とその子孫でのみ使える（スコープ検査）。

use crate::clause::{Clause, Lit, Rel};
use crate::piecewise::PwFamily;
use crate::poly::{Atom, Poly, Q};
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_KERNEL_ID: AtomicU64 = AtomicU64::new(1);

/// 証明済みの事実への不透明なハンドル。検証核の推論規則だけが作れる。
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Fact {
    kernel: u64,
    idx: u32,
}

impl Fact {
    /// 導出の順番（表示用）
    pub fn index(&self) -> usize {
        self.idx as usize
    }
}

/// 場合分けの木の枝。番号は検証核が割り当てる（偽造しても範囲検査と祖先検査で弾かれる）。
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct BranchId(pub u32);

pub const ROOT: BranchId = BranchId(0);

/// 導出規則の記録（証明文の生成に使う。内容は検証核が書き込み、外部からは読むだけ）
#[derive(Clone, Debug)]
pub enum Rule {
    Axiom,
    Hypothesis { parent: BranchId, child_index: usize },
    Instantiate { premise: Fact, subst: Vec<Poly> },
    LinComb { items: Vec<(Poly, Fact, usize)> },
    Congruence { base: Poly, items: Vec<(Poly, Fact, usize)> },
    EqOrNe { poly: Poly },
    ZeroProduct { premise: Fact, lit: usize, factors: Vec<Poly> },
    NonzeroFactor { premise: Fact, lit: usize, factors: Vec<Poly>, index: usize },
    Resolve { a: Fact, la: usize, b: Fact, lb: usize },
    Trichotomy { poly: Poly },
    StrictNe { premise: Fact, lit: usize },
    PosComb { ineqs: Vec<(Q, Fact, usize)>, eqs: Vec<(Poly, Fact, usize)>, squares: Vec<(Q, Poly)>, constant: Q },
    MulIneq { a: Fact, la: usize, b: Fact, lb: usize },
    SquareRange { premise: Fact, var: u32 },
    InvAxiom { poly: Poly },
    Weaken { premise: Fact, extra: Vec<Lit> },
    Merge { parent: BranchId, facts: Vec<Option<Fact>> },
    CauchyBounded { additive: Fact, bound: Fact },
    AffineXY { premise: Fact },
    AffineFF { premise: Fact },
    AffineSquareShift { premise: Fact },
    AffineGraph { premise: Fact },
    AffineProduct { premise: Fact },
    AffineDilation { premise: Fact },
    AffinePunctured { premise: Fact },
    GraphTranspose { premise:Fact },
    SquareSupport { premise:Fact },
    MixedShift { premise: Fact, witness:[Fact;2] },
    PolarShift { premise:Fact },
    ReciprocalScale { premise:Fact },
    SupportAction { premise:Fact, square:bool },
    RayComposition { premise:Fact, transport:bool },
    SignedRay { premise: Fact, sign: Fact },
    AffineTransport { premise: Fact },
    LinearTail { premise: Fact },
    AffineCofinite { premise: Fact },
    AffineImage { premise: Fact },
    LinearScale { premise: Fact },
    LinearRay { premise: Fact },
    AffineOrbit { premise: Fact },
    AdditiveSquare { add: Fact, sq: Fact },
    ImportLemma { premise: Fact, lemma: std::rc::Rc<Kernel> },
}

#[derive(Clone, Debug)]
pub struct FactRec {
    clause: Clause,
    branch: BranchId,
    rule: Rule,
}

impl FactRec {
    pub fn clause(&self) -> &Clause {
        &self.clause
    }
    pub fn branch(&self) -> BranchId {
        self.branch
    }
    pub fn rule(&self) -> &Rule {
        &self.rule
    }
}

/// 枝の分け方
#[derive(Clone, Debug)]
pub enum Split {
    /// 変数を共有しないリテラルの組への分割: ∀x̄.(A(x̄₁) ∨ B(x̄₂)) ⇔ (∀x̄₁.A) ∨ (∀x̄₂.B)
    Components { fact: Fact },
    /// 排中律: (∀x̄. C(x̄)) ∨ (∃ā. ¬C(ā))。後者では新しい定数 ā を導入する
    ExcludedMiddle { clause: Clause, consts: Vec<u32> },
}

#[derive(Clone, Debug)]
pub struct BranchRec {
    parent: Option<BranchId>,
    depth: u32,
    children: Vec<BranchId>,
    split: Option<Split>,
    hyps: Vec<Fact>,
    contradiction: Option<Fact>,
    solution: Option<(Fact, Family)>,
    /// 区分的な解の確定（区間ごとの事実と族）
    pw_solution: Option<(Vec<Fact>, PwFamily)>,
    /// 加法的な族の確定（[f − g が加法的であるという事実, 条件の事実（あれば）] と族）
    add_solution: Option<(Vec<Fact>, AddFamily)>,
    /// 取り消された場合分けの子孫（以後どこでも使えない）
    dead: bool,
    /// この枝の場合分けから Merge で事実を持ち上げたか（取り消し不可になる）
    merged: bool,
}

impl BranchRec {
    pub fn is_dead(&self) -> bool {
        self.dead
    }
    pub fn parent(&self) -> Option<BranchId> {
        self.parent
    }
    pub fn depth(&self) -> u32 {
        self.depth
    }
    pub fn children(&self) -> &[BranchId] {
        &self.children
    }
    pub fn split(&self) -> Option<&Split> {
        self.split.as_ref()
    }
    pub fn hyps(&self) -> &[Fact] {
        &self.hyps
    }
    pub fn contradiction(&self) -> Option<Fact> {
        self.contradiction
    }
    pub fn solution(&self) -> Option<&(Fact, Family)> {
        self.solution.as_ref()
    }
    pub fn pw_solution(&self) -> Option<&(Vec<Fact>, PwFamily)> {
        self.pw_solution.as_ref()
    }
    pub fn add_solution(&self) -> Option<&(Vec<Fact>, AddFamily)> {
        self.add_solution.as_ref()
    }
    /// 解の形が確定した葉か（多項式・区分的・加法的のいずれか）
    pub fn is_settled(&self) -> bool {
        self.solution.is_some() || self.pw_solution.is_some() || self.add_solution.is_some()
    }
}

#[derive(Clone, Debug)]
pub struct ConstRec {
    branch: BranchId,
}

impl ConstRec {
    pub fn branch(&self) -> BranchId {
        self.branch
    }
}

/// 解であることが検証された関数の族 x ↦ g(x; p̄)。
/// g は Var(0) と「変数を含まない原子」(f(0) などのパラメータ) の多項式。
/// 検証核は、各パラメータを独立な記号とみなして、すべての値で方程式が恒等的に成り立つことを確認済み。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Family {
    kernel: u64,
    g: Poly,
    template: Poly,
    params: Vec<Atom>,
}

impl Family {
    /// 元の形（パラメータは f(0) などの原子のまま）
    pub fn g(&self) -> &Poly {
        &self.g
    }
    /// パラメータを Var(2), Var(3), … に置き換えた形（引数は Var(0)）
    pub fn template(&self) -> &Poly {
        &self.template
    }
    pub fn params(&self) -> &[Atom] {
        &self.params
    }
}

/// 解であることが検証された「加法的関数を含む族」x ↦ A(x) + g(x; p̄)（A は任意の加法的関数）。
/// 加法的関数とは、任意の実数 s, t で A(s + t) = A(s) + A(t) を満たす関数（コーシーの関数方程式の解）。
/// 検証核は、任意の加法的関数 A と任意のパラメータの値で、この関数が方程式を満たすことを確認済み。
/// 加法的関数には A(x) = ax の形でないもの（ハメル基底を使って作れる、グラフが平面で稠密な関数）も存在するので、
/// この族を解にもつ方程式には病的な解が存在する。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AddFamily {
    kernel: u64,
    g: Poly,
    template: Poly,
    params: Vec<Atom>,
    kind: AddKind,
}

/// 加法的関数 A に課す条件。
/// Involution: A(A(t)) = t（対合）、Projection: A(A(t)) = A(t)（射影）。どちらも ax の形でないもの
/// （ハメル基底を 2 つに分け、一方で t ↦ t、他方で t ↦ −t または t ↦ 0 とした加法的関数）が存在する。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddKind {
    Free,
    Involution,
    Projection,
    /// 存在証明専用：a x + b P(x)、P: R→Q は Q 線形、P(1)=c。
    RankOne { a: i8, b: i8, c: i8 },
}

/// 変換後に残る F は全て P の値であり有理数。各単項式を r·u に分け
/// （r は係数と P 値の積、u は変数だけの積）、P(ru)=rP(u)、P(1)=c。
/// 異なる P(u) は自由な記号とみなすので恒等的一致のみが十分条件。
/// 1 と √2 を含むハメル基底で P(1)=c, P(√2)=1、他は 0 とすれば
/// 非実線形な P が存在し、b≠0 なら a id+bP も非実線形となる。
pub fn expand_rank_one(p: &Poly, a: i8, b: i8, c: i8) -> Poly {
    p.transform(&mut |atom| {
        let Atom::F(t) = atom else { return Poly::from_atom(atom) };
        let mut result = t.mul(&Poly::int(a.into()));
        for (m, coeff) in t.terms() {
            let mut scalar = Poly::constant(coeff.clone()).mul(&Poly::int(b.into()));
            let mut u = Poly::one();
            for (z, n) in m.factors() {
                let v = Poly::from_atom(z.clone()).pow(*n);
                if matches!(z, Atom::F(_)) { scalar = scalar.mul(&v); }
                else { u = u.mul(&v); }
            }
            let image = if u == Poly::one() { Poly::int(c.into()) } else { Poly::f(u) };
            result = result.add(&scalar.mul(&image));
        }
        result
    })
}

impl AddFamily {
    pub fn kind(&self) -> AddKind {
        self.kind
    }
    /// 元の形（パラメータは f(0) などの原子のまま）
    pub fn g(&self) -> &Poly {
        &self.g
    }
    /// パラメータを Var(2), Var(3), … に置き換えた形（引数は Var(0)）
    pub fn template(&self) -> &Poly {
        &self.template
    }
    pub fn params(&self) -> &[Atom] {
        &self.params
    }
}

/// 結論: すべての葉が閉じているか解の形が決まっていれば complete。
/// add_families が空でなければ、解の集合は加法的関数を含む族を含む（病的な解をもつ）。
#[derive(Clone, Debug)]
pub struct Conclusion {
    pub range_form: Option<crate::RangeForm>,
    pub complete: bool,
    pub families: Vec<Family>,
    pub pw_families: Vec<PwFamily>,
    pub add_families: Vec<AddFamily>,
    pub open_leaves: Vec<BranchId>,
}

#[derive(Debug)]
pub struct Kernel {
    id: u64,
    lhs: Poly,
    rhs: Poly,
    facts: Vec<FactRec>,
    branches: Vec<BranchRec>,
    consts: Vec<ConstRec>,
    axiom: Fact,
    range: Option<(crate::RangeForm, Vec<Family>, Vec<PwFamily>)>,
}

type R<T> = Result<T, String>;

impl Kernel {
    /// 方程式 ∀x,y: lhs = rhs を公理として検証核を作る。x = Var(0), y = Var(1)。
    pub fn new(lhs: Poly, rhs: Poly) -> R<Kernel> {
        for p in [&lhs, &rhs] {
            if p.vars().iter().any(|&v| v > 1) || !p.consts().is_empty() || p.has_inv() {
                return Err("方程式は変数 x, y と f だけで書かれていなければならない".into());
            }
        }
        let id = NEXT_KERNEL_ID.fetch_add(1, Ordering::Relaxed);
        let mut k = Kernel {
            id,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            facts: Vec::new(),
            branches: vec![BranchRec {
                parent: None,
                depth: 0,
                children: vec![],
                split: None,
                hyps: vec![],
                contradiction: None,
                solution: None,
                pw_solution: None,
                add_solution: None,
                dead: false,
                merged: false,
            }],
            consts: Vec::new(),
            axiom: Fact { kernel: id, idx: 0 },
            range: None,
        };
        // 規則 Axiom: 与えられた方程式そのもの。f は方程式を満たすと仮定しているので成り立つ。
        let c = Clause::new(2, vec![Lit::eq(lhs.sub(&rhs))])?;
        k.axiom = k.push(c, ROOT, Rule::Axiom);
        Ok(k)
    }

    // ------------------------------------------------------------------
    // 読み取り用

    pub fn axiom(&self) -> Fact {
        self.axiom
    }
    pub fn equation(&self) -> (&Poly, &Poly) {
        (&self.lhs, &self.rhs)
    }
    pub fn fact(&self, f: Fact) -> &FactRec {
        assert_eq!(f.kernel, self.id, "別の検証核の事実");
        &self.facts[f.idx as usize]
    }
    pub fn clause(&self, f: Fact) -> &Clause {
        &self.fact(f).clause
    }
    pub fn num_facts(&self) -> usize {
        self.facts.len()
    }
    /// i 番目の事実（表示・走査用）
    pub fn fact_at(&self, i: usize) -> Option<Fact> {
        if i < self.facts.len() {
            Some(Fact { kernel: self.id, idx: i as u32 })
        } else {
            None
        }
    }
    pub fn branch(&self, b: BranchId) -> &BranchRec {
        &self.branches[b.0 as usize]
    }
    pub fn num_branches(&self) -> usize {
        self.branches.len()
    }
    pub fn consts(&self) -> &[ConstRec] {
        &self.consts
    }

    /// a が b の祖先または b 自身か
    pub fn is_ancestor(&self, a: BranchId, b: BranchId) -> bool {
        let mut cur = Some(b);
        while let Some(c) = cur {
            if c == a {
                return true;
            }
            cur = self.branches[c.0 as usize].parent;
        }
        false
    }

    /// 枝が閉じている（矛盾が導かれた、またはすべての子が閉じている）
    pub fn is_closed(&self, b: BranchId) -> bool {
        let r = &self.branches[b.0 as usize];
        if r.contradiction.is_some() {
            return true;
        }
        !r.children.is_empty() && r.children.iter().all(|&c| self.is_closed(c))
    }
    /// 祖先を含めて閉じているか
    pub fn is_dead(&self, b: BranchId) -> bool {
        let mut cur = Some(b);
        while let Some(c) = cur {
            if self.branches[c.0 as usize].contradiction.is_some() {
                return true;
            }
            cur = self.branches[c.0 as usize].parent;
        }
        self.is_closed(b)
    }

    // ------------------------------------------------------------------
    // 内部検査

    fn check_fact(&self, f: Fact) -> R<&FactRec> {
        if f.kernel != self.id || (f.idx as usize) >= self.facts.len() {
            return Err("この検証核の事実ではない".into());
        }
        Ok(&self.facts[f.idx as usize])
    }
    fn check_branch(&self, b: BranchId) -> R<()> {
        if (b.0 as usize) >= self.branches.len() {
            return Err("存在しない枝".into());
        }
        if self.branches[b.0 as usize].dead {
            return Err("取り消された枝".into());
        }
        Ok(())
    }
    /// 事実 f が枝 target で使える（f の枝が target の祖先または自身）ことを確かめて節を返す
    fn premise(&self, f: Fact, target: BranchId) -> R<&Clause> {
        let rec = self.check_fact(f)?;
        if !self.is_ancestor(rec.branch, target) {
            return Err("前提の事実がこの枝では使えない（祖先の枝の事実ではない）".into());
        }
        Ok(&rec.clause)
    }
    /// 探索部が与えた式の検査: 変数番号 < nvars、定数は target で有効（スコープ内）
    fn check_term(&self, p: &Poly, nvars: u32, target: BranchId) -> R<()> {
        if let Some(&m) = p.vars().iter().next_back() {
            if m >= nvars {
                return Err(format!("式の変数番号 {} が範囲外", m));
            }
        }
        for c in p.consts() {
            let cr = self.consts.get(c as usize).ok_or("存在しない定数")?;
            if !self.is_ancestor(cr.branch, target) {
                return Err("定数がこの枝のスコープ外".into());
            }
        }
        Ok(())
    }
    fn check_clause_terms(&self, c: &Clause, target: BranchId) -> R<()> {
        for l in c.lits() {
            self.check_term(l.poly(), c.nvars(), target)?;
        }
        Ok(())
    }
    fn lit_of<'a>(c: &'a Clause, i: usize) -> R<&'a Lit> {
        c.lits().get(i).ok_or_else(|| "リテラル番号が範囲外".to_string())
    }
    fn side_lits(c: &Clause, i: usize) -> Vec<Lit> {
        c.lits().iter().enumerate().filter(|(j, _)| *j != i).map(|(_, l)| l.clone()).collect()
    }

    fn push(&mut self, clause: Clause, branch: BranchId, rule: Rule) -> Fact {
        let f = Fact { kernel: self.id, idx: self.facts.len() as u32 };
        let is_false = clause.is_false();
        self.facts.push(FactRec { clause, branch, rule });
        if is_false {
            let br = &mut self.branches[branch.0 as usize];
            if br.contradiction.is_none() {
                br.contradiction = Some(f);
            }
        }
        f
    }

    // ------------------------------------------------------------------
    // 推論規則

    /// 規則 Instantiate（全称例化）:
    /// ∀v̄. C(v̄) が成り立つなら、任意の式 t̄（f を含んでもよい。f の値も実数なので）を代入した
    /// ∀w̄. C(t̄(w̄)) も成り立つ。式中の定数は target の枝で有効でなければならない。
    pub fn instantiate(&mut self, target: BranchId, premise: Fact, subst: Vec<Poly>, nvars: u32) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        if subst.len() != c.nvars() as usize {
            return Err("代入の個数が変数の個数と一致しない".into());
        }
        for t in &subst {
            self.check_term(t, nvars, target)?;
        }
        let lits = c.lits().iter().map(|l| l.subst_vars(&subst)).collect();
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::Instantiate { premise, subst }))
    }

    /// 規則 LinComb（多項式係数の一次結合）:
    /// 各前提 i の選ばれたリテラルが p_i = 0（残りを S_i とする）で、変数は番号で共有する
    /// （各前提は全称なので、同じ値を代入した例と見なせる）。任意の多項式 c_i について
    /// 「Σ c_i p_i = 0 ∨ S_1 ∨ … ∨ S_k」が成り立つ。
    /// 根拠: どの S_i も偽になる点では各 p_i = 0 なので、Σ c_i p_i = 0。
    pub fn lincomb(&mut self, target: BranchId, nvars: u32, items: Vec<(Poly, Fact, usize)>) -> R<Fact> {
        self.check_branch(target)?;
        if items.is_empty() {
            return Err("一次結合の項がない".into());
        }
        let mut sum = Poly::zero();
        let mut side = Vec::new();
        for (coef, f, li) in &items {
            let c = self.premise(*f, target)?;
            if c.nvars() > nvars {
                return Err("前提の変数が多すぎる".into());
            }
            let l = Self::lit_of(c, *li)?;
            if l.rel() != Rel::Eq {
                return Err("一次結合は等式リテラルにだけ使える".into());
            }
            self.check_term(coef, nvars, target)?;
            sum = sum.add(&coef.mul(l.poly()));
            side.extend(Self::side_lits(c, *li));
        }
        let mut lits = vec![Lit::eq(sum)];
        lits.extend(side);
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::LinComb { items }))
    }

    /// 規則 Congruence（関数の合同性）:
    /// 各前提 i の選ばれたリテラルが p_i = 0（残り S_i）で、変数は番号で共有する。任意の式 u と多項式 m_i について
    /// 「f(u + Σ m_i p_i) − f(u) = 0 ∨ S_1 ∨ … ∨ S_k」。
    /// 根拠: どの S_i も偽になる点では各 p_i = 0 なので u + Σ m_i p_i = u となり、f の値も等しい。
    pub fn congruence(&mut self, target: BranchId, nvars: u32, base: Poly, items: Vec<(Poly, Fact, usize)>) -> R<Fact> {
        self.check_branch(target)?;
        if items.is_empty() {
            return Err("合同性の前提がない".into());
        }
        self.check_term(&base, nvars, target)?;
        let mut arg = base.clone();
        let mut side = Vec::new();
        for (m, f, li) in &items {
            let c = self.premise(*f, target)?;
            if c.nvars() > nvars {
                return Err("前提の変数が多すぎる".into());
            }
            let l = Self::lit_of(c, *li)?;
            if l.rel() != Rel::Eq {
                return Err("合同性は等式リテラルにだけ使える".into());
            }
            self.check_term(m, nvars, target)?;
            arg = arg.add(&m.mul(l.poly()));
            side.extend(Self::side_lits(c, *li));
        }
        let p = Poly::f(arg).sub(&Poly::f(base.clone()));
        let mut lits = vec![Lit::eq(p)];
        lits.extend(side);
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::Congruence { base, items }))
    }

    /// 規則 EqOrNe（排中律, リテラル版）: 任意の式 p について「p = 0 ∨ p ≠ 0」。
    pub fn eq_or_ne(&mut self, target: BranchId, nvars: u32, poly: Poly) -> R<Fact> {
        self.check_branch(target)?;
        self.check_term(&poly, nvars, target)?;
        let out = Clause::new(nvars, vec![Lit::eq(poly.clone()), Lit::ne(poly.clone())])?;
        Ok(self.push(out, target, Rule::EqOrNe { poly }))
    }

    /// 規則 ZeroProduct（積が 0 なら因子のどれかが 0）:
    /// 選ばれたリテラルが p = 0 で、探索部が示した因子の積 Π q_j が p の 0 でない定数倍に
    /// 厳密に一致するなら「q_1 = 0 ∨ … ∨ q_m = 0 ∨ S」。根拠: 実数は整域。
    pub fn zero_product(&mut self, target: BranchId, premise: Fact, lit: usize, factors: Vec<Poly>) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        let l = Self::lit_of(&c, lit)?;
        if l.rel() != Rel::Eq {
            return Err("ZeroProduct は等式リテラルにだけ使える".into());
        }
        Self::check_product(l.poly(), &factors)?;
        for q in &factors {
            self.check_term(q, c.nvars(), target)?;
        }
        let mut lits: Vec<Lit> = factors.iter().map(|q| Lit::eq(q.clone())).collect();
        lits.extend(Self::side_lits(&c, lit));
        let out = Clause::new(c.nvars(), lits)?;
        Ok(self.push(out, target, Rule::ZeroProduct { premise, lit, factors }))
    }

    /// 規則 NonzeroFactor（積が 0 でなければ各因子も 0 でない）:
    /// 選ばれたリテラルが p ≠ 0 で Π q_j が p の 0 でない定数倍なら「q_index ≠ 0 ∨ S」。
    pub fn nonzero_factor(&mut self, target: BranchId, premise: Fact, lit: usize, factors: Vec<Poly>, index: usize) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        let l = Self::lit_of(&c, lit)?;
        if l.rel() != Rel::Ne {
            return Err("NonzeroFactor は ≠ リテラルにだけ使える".into());
        }
        Self::check_product(l.poly(), &factors)?;
        let q = factors.get(index).ok_or("因子番号が範囲外")?.clone();
        self.check_term(&q, c.nvars(), target)?;
        let mut lits = vec![Lit::ne(q)];
        lits.extend(Self::side_lits(&c, lit));
        let out = Clause::new(c.nvars(), lits)?;
        Ok(self.push(out, target, Rule::NonzeroFactor { premise, lit, factors, index }))
    }

    fn check_product(p: &Poly, factors: &[Poly]) -> R<()> {
        if factors.is_empty() {
            return Err("因子がない".into());
        }
        let mut prod = Poly::one();
        for q in factors {
            prod = prod.mul(q);
        }
        if p.is_zero() || prod.is_zero() || prod.monic() != p.monic() {
            return Err("因子の積が元の多項式の定数倍に一致しない".into());
        }
        Ok(())
    }

    /// 規則 Resolve（導出原理）:
    /// 「L ∨ A」と「¬L ∨ B」から「A ∨ B」。変数は番号で共有する。
    /// ¬(p=0) は p≠0、¬(p>0) は −p≥0、¬(p≥0) は −p>0（正規化後に厳密一致を要求）。
    pub fn resolve(&mut self, target: BranchId, a: Fact, la: usize, b: Fact, lb: usize) -> R<Fact> {
        self.check_branch(target)?;
        let ca = self.premise(a, target)?.clone();
        let cb = self.premise(b, target)?.clone();
        let l1 = Self::lit_of(&ca, la)?;
        let l2 = Self::lit_of(&cb, lb)?;
        if l1.negate() != *l2 {
            return Err("リテラルが互いの否定になっていない".into());
        }
        let nvars = ca.nvars().max(cb.nvars());
        let mut lits = Self::side_lits(&ca, la);
        lits.extend(Self::side_lits(&cb, lb));
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::Resolve { a, la, b, lb }))
    }

    /// 規則 Trichotomy（三分律）: 任意の式 p について「p > 0 ∨ p = 0 ∨ −p > 0」。
    pub fn trichotomy(&mut self, target: BranchId, nvars: u32, poly: Poly) -> R<Fact> {
        self.check_branch(target)?;
        self.check_term(&poly, nvars, target)?;
        let lits = vec![Lit::gt(poly.clone()), Lit::eq(poly.clone()), Lit::gt(poly.neg())];
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::Trichotomy { poly }))
    }

    /// 規則 StrictNe: 「p > 0 ∨ S」から「p ≠ 0 ∨ S」。
    pub fn strict_ne(&mut self, target: BranchId, premise: Fact, lit: usize) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        let l = Self::lit_of(&c, lit)?;
        if l.rel() != Rel::Gt {
            return Err("StrictNe は > リテラルにだけ使える".into());
        }
        let mut lits = vec![Lit::ne(l.poly().clone())];
        lits.extend(Self::side_lits(&c, lit));
        let out = Clause::new(c.nvars(), lits)?;
        Ok(self.push(out, target, Rule::StrictNe { premise, lit }))
    }

    /// 規則 PosComb（非負結合）:
    /// 不等式リテラル p_i ≥ 0 または p_i > 0 に非負の有理数 a_i を、等式リテラル e_j = 0 に任意の多項式 c_j を、
    /// 任意の式 s_k の平方に非負の有理数 d_k を掛け、非負の定数 κ を加えた
    /// q = Σ a_i p_i + Σ c_j e_j + Σ d_k s_k² + κ について「q ≥ 0 ∨ 各前提の残り」。
    /// strict を求めた場合は、a_i > 0 の厳密不等式 (>) の前提があるか κ > 0 のときに限り「q > 0」。
    /// 根拠: 非負の数の非負結合は非負、平方は非負。正の数を加えれば正。
    pub fn pos_comb(
        &mut self,
        target: BranchId,
        nvars: u32,
        ineqs: Vec<(Q, Fact, usize)>,
        eqs: Vec<(Poly, Fact, usize)>,
        squares: Vec<(Q, Poly)>,
        constant: Q,
        strict: bool,
    ) -> R<Fact> {
        self.check_branch(target)?;
        if constant.is_negative() {
            return Err("定数は非負でなければならない".into());
        }
        let mut sum = Poly::constant(constant.clone());
        let mut side = Vec::new();
        let mut strict_ok = constant.is_positive();
        for (a, f, li) in &ineqs {
            if a.is_negative() {
                return Err("不等式の係数は非負でなければならない".into());
            }
            let c = self.premise(*f, target)?;
            if c.nvars() > nvars {
                return Err("前提の変数が多すぎる".into());
            }
            let l = Self::lit_of(c, *li)?;
            match l.rel() {
                Rel::Gt => {
                    if a.is_positive() {
                        strict_ok = true
                    }
                }
                Rel::Ge => {}
                _ => return Err("不等式リテラルではない".into()),
            }
            sum = sum.add(&l.poly().scale(a));
            side.extend(Self::side_lits(c, *li));
        }
        for (cf, f, li) in &eqs {
            let c = self.premise(*f, target)?;
            if c.nvars() > nvars {
                return Err("前提の変数が多すぎる".into());
            }
            let l = Self::lit_of(c, *li)?;
            if l.rel() != Rel::Eq {
                return Err("等式リテラルではない".into());
            }
            self.check_term(cf, nvars, target)?;
            sum = sum.add(&cf.mul(l.poly()));
            side.extend(Self::side_lits(c, *li));
        }
        for (d, s) in &squares {
            if d.is_negative() {
                return Err("平方の係数は非負でなければならない".into());
            }
            self.check_term(s, nvars, target)?;
            sum = sum.add(&s.mul(s).scale(d));
        }
        if strict && !strict_ok {
            return Err("厳密不等式を導く根拠がない".into());
        }
        let mut lits = vec![if strict { Lit::gt(sum) } else { Lit::ge(sum) }];
        lits.extend(side);
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::PosComb { ineqs, eqs, squares, constant }))
    }

    /// 規則 MulIneq（不等式の積）: 「p ⋈ 0 ∨ A」「q ⋈ 0 ∨ B」（⋈ は ≥ か >）から「pq ⋈' 0 ∨ A ∨ B」。
    /// ⋈' は両方 > のとき >、それ以外は ≥。根拠: 非負同士の積は非負、正同士の積は正。
    pub fn mul_ineq(&mut self, target: BranchId, a: Fact, la: usize, b: Fact, lb: usize) -> R<Fact> {
        self.check_branch(target)?;
        let ca = self.premise(a, target)?.clone();
        let cb = self.premise(b, target)?.clone();
        let l1 = Self::lit_of(&ca, la)?;
        let l2 = Self::lit_of(&cb, lb)?;
        let ok = |r: Rel| r == Rel::Gt || r == Rel::Ge;
        if !ok(l1.rel()) || !ok(l2.rel()) {
            return Err("不等式リテラルではない".into());
        }
        let p = l1.poly().mul(l2.poly());
        let lit = if l1.rel() == Rel::Gt && l2.rel() == Rel::Gt { Lit::gt(p) } else { Lit::ge(p) };
        let nvars = ca.nvars().max(cb.nvars());
        let mut lits = vec![lit];
        lits.extend(Self::side_lits(&ca, la));
        lits.extend(Self::side_lits(&cb, lb));
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::MulIneq { a, la, b, lb }))
    }

    /// 規則 SquareRange（平方の値域）:
    /// 前提の節 C が、ある節 C'(t) の変数 v を v² に置き換えたもの C'(v²) と（正規化後に）厳密に一致するなら
    /// 「∀t. t < 0 ∨ C'(t)」（C' の変数 v を t と読む）。根拠: t ≥ 0 なら t = (√t)² なので C'(t) = C(√t)。
    pub fn square_range(&mut self, target: BranchId, premise: Fact, var: u32, pre: Clause) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        if pre.nvars() != c.nvars() || var >= c.nvars() {
            return Err("変数の個数が合わない".into());
        }
        self.check_clause_terms(&pre, target)?;
        let mut s: Vec<Poly> = (0..c.nvars()).map(Poly::var).collect();
        s[var as usize] = Poly::var(var).pow(2);
        let back = Clause::new(c.nvars(), pre.lits().iter().map(|l| l.subst_vars(&s)).collect())?;
        if back != c {
            return Err("前提が C'(v²) の形になっていない".into());
        }
        let mut lits = pre.lits().to_vec();
        lits.push(Lit::gt(Poly::var(var).neg()));
        let out = Clause::new(c.nvars(), lits)?;
        Ok(self.push(out, target, Rule::SquareRange { premise, var }))
    }

    /// 規則 InvAxiom（逆数）: 任意の式 u について「u = 0 ∨ u·inv(u) − 1 = 0」。
    /// inv は u ≠ 0 で 1/u、u = 0 で 0 と定めた全域関数なので常に成り立つ。
    pub fn inv_axiom(&mut self, target: BranchId, nvars: u32, poly: Poly) -> R<Fact> {
        self.check_branch(target)?;
        self.check_term(&poly, nvars, target)?;
        let lits = vec![Lit::eq(poly.clone()), Lit::eq(poly.mul(&Poly::inv(poly.clone())).sub(&Poly::one()))];
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::InvAxiom { poly }))
    }

    /// 規則 Weaken（弱化）: 「A」から「A ∨ B」。
    pub fn weaken(&mut self, target: BranchId, premise: Fact, extra: Vec<Lit>, nvars: u32) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        if nvars < c.nvars() {
            return Err("変数の個数が足りない".into());
        }
        for l in &extra {
            self.check_term(l.poly(), nvars, target)?;
        }
        let mut lits = c.lits().to_vec();
        lits.extend(extra.iter().cloned());
        let out = Clause::new(nvars, lits)?;
        Ok(self.push(out, target, Rule::Weaken { premise, extra }))
    }

    /// 規則 AffineXY（既知の型 f(xy + g(x)) = x f(y) + h(x) の解は 1 次関数）:
    /// 前提が単位等式「∀x,y. λ(f(a·u·v + G) − a·u·f(v) − H) = 0」（a は 0 でない有理数、(u, v) は (x, y) か (y, x)、
    /// G と H は v を含まない式。f の引数の中にも v を含まない）なら「∀x. f(x) − (f(1) − f(0))·x − f(0) = 0」。
    /// 根拠（関数 g, h を G, H の値として固定し、u を a·u に置き換えて a = 1 とする）: P(x, y): f(xy + g(x)) = x f(y) + h(x)。
    ///  (1) f(y + c) = f(y) + d（定数 c ≠ 0）なら、P(x, y + c) と P(x, y) から f(y + g(x) + xc) = f(y + g(x)) + xd（x ≠ 0、
    ///      x = 0 でも明らか）。y = −g(x) として f(xc) = f(0) + xd、よって f は 1 次。
    ///  (2) P(−1, y): f(−y + g(−1)) = −f(y) + h(−1)。これを P(x, ·) に入れて、x ≠ 0 で
    ///      f(−y + x g(−1) + 2g(x)) = −f(y) + x h(−1) + 2h(x)。ある t ≠ 0 で a := t g(−1) + 2g(t) ≠ g(−1) なら、
    ///      f(−y + a) = −f(y) + b と P(−1, ·) から f(y) = f(y − a + g(−1)) + h(−1) − b となり、(1) より 1 次。
    ///  (3) そうでなければ、すべての x ≠ 0 で x g(−1) + 2g(x) = g(−1)、同じ式から x h(−1) + 2h(x) = h(−1)。
    ///      よって x ≠ 0 で g(x) = c(x − 1)、h(x) = d(x − 1)。y = y₀（y₀ ≠ −c）を固定すると xy₀ + c(x − 1) は
    ///      x ≠ 0 で −c 以外のすべての値をとるので、f は 1 点 k を除いて 1 次 f(t) = αt + β。十分大きい x, y の比較で
    ///      αc = β + d、さらに y = k（k ≠ −c のとき）または y = −c（k = −c のとき）を入れて大きい x をとると
    ///      f(k) = αk + β。よって f はすべての点で 1 次。
    ///  1 次関数 f(x) = αx + β では β = f(0)、α = f(1) − f(0)。
    ///  前提は「u = 0 ∨ （上の形）」（u ≠ 0 でだけ成り立つ）でもよい: 上の証明は (1)(2)(3) とも u ≠ 0 での等式しか使わない
    ///  （(1) の結論 f(xc) = f(0) + xd は x = 0 で自明、(2) は x = −1 と x ≠ 0、(3) は y を固定して x ≠ 0 を動かすだけ）。
    pub fn affine_xy(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        if c.nvars() != 2 || c.lits().iter().any(|l| l.rel() != Rel::Eq) {
            return Err("AffineXY の前提は 2 変数の等式（と u = 0）".into());
        }
        let ok = match c.lits().len() {
            1 => Self::is_affine_xy_form(c.lits()[0].poly()).is_some(),
            2 => (0..2).any(|i| {
                let side = &c.lits()[1 - i];
                match Self::is_affine_xy_form(c.lits()[i].poly()) {
                    Some(u) => *side == Lit::eq(Poly::var(u)),
                    None => false,
                }
            }),
            _ => false,
        };
        if !ok {
            return Err("f(a·xy + g(x)) − a·x·f(y) − h(x) の形（と x = 0）でない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let f1 = Poly::f(Poly::one());
        let concl = Poly::f(x.clone()).sub(&f1.sub(&f0).mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(concl)])?;
        Ok(self.push(out, target, Rule::AffineXY { premise }))
    }

    /// 規則 AffineFF（既知の型 f(c·f(x)f(y) + g(x)) = d·y·f(x) + h(x) の解は 1 次関数）:
    /// 前提が単位等式「∀x,y. λ(f(c·f(u)·f(v) + G) − d·v·f(u) − H) = 0」（c, d は 0 でない有理数、(u, v) は (x, y) か (y, x)、
    /// G・H は v を含まない）なら「∀x. f(x) − (f(1) − f(0))·x − f(0) = 0」。
    /// 根拠: f ≡ 0 なら結論は自明。そうでなければ f(a) ≠ 0 となる a がある。P(a, y): f(c f(a) f(y) + G(a)) = d f(a) y + H(a) の
    /// 右辺は y のすべての実数値をとるので f は全射、左辺は f(y) で決まるので f は単射。逆関数 φ は
    /// φ(z) = (f(c f(a) z + G(a)) − H(a))/(d f(a))。f(x) ≠ 0 の x と任意の w で y = φ(w/(c f(x))) とすると
    /// f(w + G(x)) = d f(x) φ(w/(c f(x))) + H(x)。t = f(x)/f(a)、w = t(v − G(a)) とおけば
    /// f(t v + G(x) − t G(a)) = t f(v) + H(x) − t H(a)。f は全単射なので t は 0 以外のすべての実数をとり、x は t で決まる。
    /// よって「t ≠ 0 で f(t v + G̃(t)) = t f(v) + K(t)」となり、AffineXY（前提が t ≠ 0 でだけ成り立つ形）により f は 1 次。
    pub fn affine_ff(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?.clone();
        if c.lits().len() != 1 || c.lits()[0].rel() != Rel::Eq || c.nvars() != 2 {
            return Err("AffineFF の前提は 2 変数の単位等式".into());
        }
        if !Self::is_affine_ff_form(c.lits()[0].poly()) {
            return Err("f(c·f(x)f(y) + g(x)) − d·y·f(x) − h(x) の形でない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let f1 = Poly::f(Poly::one());
        let concl = Poly::f(x.clone()).sub(&f1.sub(&f0).mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(concl)])?;
        Ok(self.push(out, target, Rule::AffineFF { premise }))
    }

    /// f(a f(x)+b B(y)+c)=d x+e D(y)+h (a,b,d,e は非零有理数、c,h は閉じた式)。
    /// B,D は y², f(y)², y f(y), f(y²) のいずれか。少なくとも一方は最初の二つ。
    /// f(y²) の相手は f(y)² に限る。x,y の交換も許す。
    ///
    /// y を固定すれば右辺の全射性と x の分離から f は全単射。y を変えると
    /// グラフは (b ΔB, e ΔD) で平行移動不変（a f(x) が全実数を走る）。
    /// 平方側の差は全実数を走るので f または逆関数の増分が始点によらず、
    /// F=f-f(0) は加法的な全単射。x 方向の差より F∘F=(d/a)id。
    /// y,-y の和から y=0 の二倍を引くと F(B₂)=k D₂ (k=e/b)。
    /// B₂,D₂ は上の四種類の f を F に替えた式。
    /// ・ともに平方なら F は非負半直線上で符号が一定なので連続、従って線形。
    /// ・F(y²) と F(y)² の組なら F∘F または単射性で F(y)²=定数·y²。
    ///   加法性により y+1 と比べれば F(y)=F(1)y。
    /// ・混合項なら必要に応じて両辺に F を作用させ、z=y または F(y) として
    ///   F(z²)=r z F(z) (r≠0)。z=1 と単射性から r=1、z+1 との比較で線形。
    pub fn affine_square_shift(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?;
        if c.nvars() != 2 || c.lits().len() != 1 || c.lits()[0].rel() != Rel::Eq
            || !Self::square_shift_form(c.lits()[0].poly())
        {
            return Err("平方を含む全単射型の平行移動でない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineSquareShift { premise }))
    }

    /// 乗積による再変数化。x≠0 のとき t=xy は全実数を走る。a,b は非零有理数。
    /// (1) f(a f(t)+G(x))=b t+H(x) が AffineSquareShift の型なら同じ結論。
    /// x=0 が使えない点に注意。f は x=1 で全単射。x², f(x)² の値域は
    /// 半直線から高々一点を除いたものなので差は依然全実数。F=f−f(0) は加法的。
    /// x と −x の和から定数部分を取り除くには、0 の代わりに 2x と −2x の和から
    /// x と −x の和を引く（2次部分の6倍）。以後は同じで、0 では2次式は自明。
    /// (2) f(a f(t)+G(x))=b y f(x)+H(x)。x=0 により f(0)=0。
    /// 非零関数なら f(x)≠0 の点で全単射。s=a f(t) とすると
    /// f(s+G(x))=b f(x)/x · f⁻¹(s/a)+H(x)。x と 1 を比べれば
    /// f(u+δ)=r f(u)+k、r=f(x)/(x f(1))。r≠1 なら右辺のアフィン写像の
    /// 不動点を全射性で実現し、単射性より δ=0。その場合も全射性から r=1 で矛盾。
    /// (3) f(a t+c x²+C)=b f(t)+d D(x)+H、D=x², f(x)², x f(x)。
    /// x² の差より F は加法的。正負と2倍を比較して cF(x²)=d D₂(x)。
    /// 平方なら半直線上で符号一定。混合なら x+1 と比べ
    /// (2c−d)F(x)=d xF(1) を得るので 2c=d の場合は拒否（導分の可能性）。
    pub fn affine_product(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?;
        if c.nvars() != 2 || c.lits().len() != 1 || c.lits()[0].rel() != Rel::Eq
            || !Self::product_form(c.lits()[0].poly())
        {
            return Err("乗積を独立変数に移せる型でない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineProduct { premise }))
    }

    fn product_form(p: &Poly) -> bool {
        // 単項式 w を丸ごと取り除いた残りが y を含まないことを検査。
        let split = |q: &Poly, w: &Poly, j: u32| {
            let coef = q.terms().iter().find(|(m, _)| *m == w.terms()[0].0)?.1.clone();
            let rest = q.sub(&w.scale(&coef));
            (!rest.vars().contains(&j)).then_some((coef, rest))
        };
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.vars().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one() / lam)));
            for (i, j) in [(0, 1), (1, 0)] {
                let (x, y) = (Poly::var(i), Poly::var(j));
                let xy = x.mul(&y);
                let fxy = Poly::f(xy.clone());
                let fx = Poly::f(x.clone());
                if let Some((a, g)) = split(arg, &fxy, j) {
                    if split(&rhs, &fx.mul(&y), j).is_some() { return true; }
                    if let Some((b, h)) = split(&rhs, &xy, j) {
                        let lhs = Poly::f(Poly::f(y.clone()).scale(&a).add(&g));
                        if Self::square_shift_form(&lhs.sub(&y.scale(&b)).sub(&h)) { return true; }
                    }
                }
                if let (Some((_, g)), Some((_, h))) = (split(arg, &xy, j), split(&rhs, &fxy, j)) {
                    let Some((c, _)) = split(&g, &x.pow(2), i) else { continue };
                    if split(&h, &x.pow(2), i).is_some() || split(&h, &fx.pow(2), i).is_some() {
                        return true;
                    }
                    if let Some((d, _)) = split(&h, &x.mul(&fx), i) {
                        if &c + &c != d { return true; }
                    }
                }
            }
        }
        false
    }

    /// 二次のグラフ平行移動。f(V(x)+B(y,f(y)))=W(x)+D(y,f(y))。
    /// B,D は有理係数二次形式、V は全射、または以下の半直線の場合。
    /// V が全射なら Q=(B,D), v=(y,f(y)), v₀=(0,f(0)) として、y=0 と比較すると
    /// Q(v)−Q(v₀) はグラフの平行移動群 Γ に入る。
    /// w∈Γ とグラフ上の v について Q(v+w)−Q(v−w)=T_v w∈Γ。
    /// T_v=v₁ A+v₂ B' は極化の行列。グラフが原点を通る直線でなければ
    /// 独立な u,v がある。C=[A,B'] とし det C≠0 を要求する。
    /// [T_u,T_v]=det(u,v) C。さらに tr(T_z) が非零定数×z₁（D が y² の非零倍または全単射型なら z₂ も可：f 全射）の場合に限定する。
    /// C は T_z の無跡部分と反交換する（2×2 無跡行列の反交換子は積の跡×I、
    /// tr(C T_z)=0）。従って E=[T_u,T_v] に対して
    /// E T_z E + E² T_z = −det(E) tr(T_z) I。これで全実数倍が得られる。
    /// Γ≠0：Q がグラフ上で一定なら、零ベクトル以外の定値の場合、B,D の非自明な
    /// 線形結合が全点で零。有限個の方向に限られ、各方向で一定の非零値を取る点は
    /// 高々2個。B,D が比例なら両行列の像は同じ直線なので det C=0。
    /// Q が恒等的に零となる可能性は、B,D の一つが純粋な平方である条件で除く
    /// （f(y)² なら f≡0）。よって Γ は全実数倍に閉じ、非零移動1つで f はアフィン。
    ///
    /// V=a x², B=b y f(y), D=d y² の場合。a,b,d≠0。B/a が下に非有界なら
    /// t=V(x) の半直線上の移動 f(t+B(y))=f(t)+D(y) を B(z) でずらせば全域に及ぶ。
    /// ただしこの型の T は跡が f(y) 倍なので、D の差が全実数を走り f 全射となる
    /// ことを使う。B/a が下に有界なら b f(a s) は s≥1 で下に有界。
    /// 半直線上で二つの移動の傾きが異なると、正向きに片方・逆向きに他方を
    /// 交互に使い入力を有限区間に保ちながら出力を下方へ発散させられ矛盾。
    /// よって B(y) と D(y) は比例し y≠0 で f(y)=k y。x=0 で y を動かせば
    /// f(0)=0。全域移動の場合もこの結論（アフィン性）で十分。
    ///
    /// V=a f(x)+定数, W=c x+定数（a,c≠0 なので f 全単射）で B=b y f(y),D=d y f(y)
    /// の場合は別の十分条件。H={h:∀t f(t+h)=f(t)+r h}, r=d/b とすると
    /// b y f(y)∈H。h∈H に対し y±h で差をとり、M={s:sH⊆H} は
    /// 2b(ry+f(y)) を含む。y を y+h に替えて引けば 4d h∈M。
    /// z=2d y は z²−2b(ry+f(y))z+4d b y f(y)=0、従って全実数は M 上整かつ
    /// 次数2以下。M は体（非零元の逆数の整方程式から従う）。M にない z があれば
    /// 平方完成で u>0, u∉M, u²∈M がある。√u も次数2以下だから M(√u)=M(u)。
    /// u↦−u の共役により負の実数がこの実体内で平方となり矛盾。よって M=R。
    /// H は非零なので全実数。係数の有理性以外に連続性や可測性は仮定しない。
    pub fn affine_orbit(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?;
        if c.nvars() != 2 || c.lits().len() != 1 || c.lits()[0].rel() != Rel::Eq
            || !Self::orbit_form(c.lits()[0].poly())
        {
            return Err("二次平行移動の十分条件を満たさない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineOrbit { premise }))
    }

    /// 半直線と混合積の補題。a,b,c,d は非零有理数。t=x², s=y²。
    /// I. f(at+b f(s))=ct+d y f(y), a>0。
    /// 半直線の重なりから各切片が等しい。m=c/a として
    /// d y f(y)=mb(f(s)−f(0))。大きい正の y で f(y)=my+e を代入し
    /// 係数を比較すれば d=mb,e=f(0)=0。y=0 の半直線から全域へ戻せる。
    ///
    /// II. f(at+b f(s))=cx f(x)+ds, a>0,c≠2a。
    /// s=0 と比較。十分大きな u における f(u+h)=f(u)+k という移動の群に
    /// (b(f(s)−f(0)),ds) がある。どの移動についても大きい s と s+h で差を
    /// 取れば (bk,dh) も群に入る。よって横成分は全実数（縦成分の差は全実数）。
    /// この議論で使った移動は最初の組とその差だけ。最初の組は始点が bf(0)
    /// 以上なら有効なので、正方向を先、負方向を後に使い、両端が bf(0) 以上なら
    /// 全ての移動が有効。縦成分は横成分の加法関数 F。従って f(u)=F(u)+e
    /// (u≥bf(0)) かつ aF(x²)=cx f(x)。任意の x>0 を大きな整数倍にして
    /// 一次項と二次項を比べ e=0、aF(x²)=cx F(x)。x+1 で偏極し
    /// (2a−c)F(x)=cx F(1)。よって f は原点以外で線形。F≡0 は ds と矛盾、
    /// f(bf(0))=0 より f(0)=0。
    ///
    /// III. f(at+b f(y))=cx f(x)+d f(y), a>0。r=d/b。
    /// H={h:十分大きい u で f(u+h)=f(u)+rh} は加法群。
    /// b(f(y)−f(z))∈H。よって bc(x f(x)−z f(z))∈H。h∈H と大きい x,z で
    /// 両変数を h ずらし差をとると bc h(f(x)−f(z)+r(x−z))∈H。
    /// x をさらに h'∈H ずらすと 2cd hh'∈H。h'=b(f(x)−f(z)) を使って
    /// 分母を払い（有理数倍の閉性は仮定しない）非零 h があれば H=R。
    /// 従って f は半直線上で傾き r（II 同様、生成移動の始点については下記）。
    /// 実際 H の代わりに b(f(y)−f(z)) で生成する群を用いても上の議論は
    /// 全て同じである。基準を z=0 として II と同じ順序で移動できる。
    /// y=0 より cx f(x)=ra x² なので原点以外で非零線形、元の式の引数に
    /// 0 を実現し f(0)=0。群が零なら定数関数で、式から零関数。
    pub fn linear_ray(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise, target)?;
        if cl.nvars() != 2 || cl.lits().len() != 1 || cl.lits()[0].rel() != Rel::Eq
            || !Self::ray_form(cl.lits()[0].poly())
        {
            return Err("半直線と混合積の条件外".into());
        }
        let x = Poly::var(0);
        let eq = Poly::f(x.clone()).sub(&Poly::f(Poly::one()).mul(&x));
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::LinearRay { premise }))
    }

    fn ray_form(p: &Poly) -> bool {
        // 各単項式の係数を取得した上で全項数も検査。残りの項を無視しない。
        fn coef(t: &Poly, w: &Poly) -> Option<Q> {
            t.terms().iter().find(|(m,_)| *m == w.terms()[0].0).map(|(_,a)| a.clone())
        }
        if p.terms().len() != 3 { return false; }
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.terms().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one() / lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y) = (Poly::var(i),Poly::var(j));
                let Some(a) = coef(arg,&x.pow(2)) else { continue };
                if a <= Q::zero() { continue; }
                let fy = Poly::f(y.clone());
                let mixed = coef(&rhs,&x.mul(&Poly::f(x.clone())));
                if coef(arg,&Poly::f(y.pow(2))).is_some() {
                    if coef(&rhs,&x.pow(2)).is_some() && coef(&rhs,&y.mul(&fy)).is_some() {
                        return true;
                    }
                    if mixed.is_some_and(|c| c != &a+&a) && coef(&rhs,&y.pow(2)).is_some() {
                        return true;
                    }
                } else if coef(arg,&fy).is_some() && mixed.is_some() && coef(&rhs,&fy).is_some() {
                    return true;
                }
            }
        }
        false
    }

    /// G(x)=ax+b f(x) (ab≠0) とする。f(G(x)f(y)) が
    /// I: x(cy+d f(y)) または II: c f(x)y（c≠0）なら f は線形。
    /// I の第二因子が恒等的に零なら結論は直ちに従う（c,d 同時零は除外）。
    /// II の零関数も除く。すると片方を固定して f は全射。
    /// I で c=0 なら f(G(1)t)=dt が全 t で成立し線形。
    /// それ以外は同じ f(y) をもつ二点を比較し f は単射。f(y)=0 と
    /// 右辺の第一因子が零になる x を使い f(0)=0。
    /// f(G(x)t)=U(x)V(t) (U=x または f(x))。V(1)≠0（零なら G≡0 で矛盾）。
    /// f(G(x))=U(x)V(1) から G は全射。よって F=f/f(1) は乗法的な全単射。
    /// II は F(G(x))=F(G(1))F(x) より G(x)=G(1)x。
    /// I は G(x)/G(1)=F⁻¹(x) も乗法的。ところが左辺は αx+βF(x)
    /// (αβ≠0, α+β=1) なので平方の保存から αβ(x−F(x))²=0。
    pub fn linear_scale(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise, target)?;
        if cl.nvars() != 2 || cl.lits().len() != 1 || cl.lits()[0].rel() != Rel::Eq
            || !Self::scale_form(cl.lits()[0].poly())
        {
            return Err("混合倍率の条件外".into());
        }
        let x = Poly::var(0);
        let eq = Poly::f(x.clone()).sub(&Poly::f(Poly::one()).mul(&x));
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::LinearScale { premise }))
    }

    fn scale_form(p: &Poly) -> bool {
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.terms().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one() / lam)));
            if rhs.is_zero() { continue; }
            for (i,j) in [(0,1),(1,0)] {
                let (x,y) = (Poly::var(i),Poly::var(j));
                let (fx,fy) = (Poly::f(x.clone()),Poly::f(y.clone()));
                let allowed = |q: &Poly, u: &Poly, v: &Poly| {
                    q.terms().iter().all(|(m,_)| *m == u.terms()[0].0 || *m == v.terms()[0].0)
                };
                if allowed(arg,&x.mul(&fy),&fx.mul(&fy))
                    && (allowed(&rhs,&x.mul(&y),&x.mul(&fy)) || rhs.monic()==fx.mul(&y))
                {
                    return true;
                }
            }
        }
        false
    }

    /// f(G(x)+B(x)f(y))=W(x)+d x f(y), d≠0。S=f(R) に対し
    /// U_r(t)=W(r/d)+rt は S を S に写す。S が一点なら既にアフィン。
    /// 非零の片方向の移動があれば U_{-1} で逆向きも得る。任意の r≠0 で
    /// U_r U_{1/r} は移動なので逆移動も使え、U_r は S 上全単射。
    /// よって共役で任意の倍率の移動があり S=R。S が真部分集合なら
    /// 全ての U_r (r≠0) は可換（交換子は移動）、特に U_{-1} の唯一の
    /// 不動点 p を保つ。従って W(x)=p(1−dx) (x≠0)。
    /// (i) W が偶なら p=0 で W≡0 (x≠0)。S は全非零実数を含む。
    /// W(0)=0 も要求するので U_0 から 0∈S となり矛盾。
    /// (ii) W が x^n f(x)^m の非零倍 (m>0)、B が f(x) で割れるなら
    /// W(1/d)=0 より B(1/d)=0。原式右辺が定数でなく矛盾。
    /// S=R なら x=1 で f(G(1)+B(1)t)=W(1)+dt が全実数 t で成立しアフィン。
    pub fn affine_image(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise, target)?;
        if cl.nvars() != 2 || cl.lits().len() != 1 || cl.lits()[0].rel() != Rel::Eq
            || !Self::image_form(cl.lits()[0].poly())
        {
            return Err("像のアフィン変換の条件外".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineImage { premise }))
    }

    fn image_form(p: &Poly) -> bool {
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.vars().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y) = (Poly::var(i),Poly::var(j));
                let fy = Poly::f(y.clone());
                let term = x.mul(&fy);
                let Some((_,d)) = rhs.terms().iter().find(|(u,_)| *u == term.terms()[0].0) else { continue };
                let w = rhs.sub(&term.scale(d));
                if w.vars().contains(&j) { continue; }
                let at = |v: Poly| arg.transform(&mut |a| match a {
                    Atom::F(u) if *u==y => v.clone(),
                    _ => Poly::from_atom(a),
                });
                let g = at(Poly::zero());
                let b = at(Poly::one()).sub(&g);
                if g.vars().contains(&j) || b.vars().contains(&j) || g.add(&b.mul(&fy)) != **arg {
                    continue;
                }
                if w.subst_vars(&[Poly::zero(),Poly::zero()]).is_zero()
                    && w.subst_vars(&[Poly::var(0).neg(),Poly::var(1).neg()]) == w {
                    return true;
                }
                let fx = Poly::f(x.clone());
                let has_fx = |u: &crate::poly::Mono| u.factors().iter().any(|(a,_)| matches!(a,Atom::F(z) if **z==x));
                if let [(u,_)] = w.terms() {
                    if has_fx(u) && u.factors().iter().all(|(a,_)| {
                        let v = Poly::from_atom(a.clone());
                        v == x || v == fx
                    }) && b.terms().iter().all(|(t,_)| has_fx(t)) { return true; }
                }
            }
        }
        false
    }


    /// f(G(x)+b V)=H(x)+d f(x)f(y)。a,b,c,d は全て非零有理数。
    /// (I) V=x f(y), H=c x², G=a x² または a f(x)²。
    /// 非定数なら x=0 より f(0)=0。y=0 で f(G(x))=cx²、像は c[0,∞) を含む。
    /// bxc が a と逆符号の x について f は G(x) から 0 を通り先に延びる
    /// 半直線上でアフィン。重なりから同じ直線、傾きは非零。f(G(x)) が非有界
    /// なので G(x) も非有界であり、全域でアフィン。
    ///
    /// 以下 V=y f(x)。s=f(x)≠0 なら T_x(u,v)=(G(x)+bsu,H(x)+dsv) は
    /// グラフの自己同型。グラフの平行移動群 Γ の横成分 L は共役で bs 倍に閉じる。
    /// 任意の二つの T の順序を交換した差は移動、縦成分が全て零なら、
    /// 出力軸の変換は可換で、倍率1でないものがあれば共通不動点 q がある。
    /// (II) H=c x², G=a x² または f(x) の倍数（x のみの式）。
    /// y=0 より c x²=s'−ds f(0) (s' は像の元)、従って像は無限。
    /// 共通不動点があれば s≠0 で c x²=q(1−ds)。s=0 の点は有限：
    /// G が f(x) の倍数なら c x²=f(0)、G=a x² なら x≠0 で
    /// f(a x²)=c x²≠0 に上式を適用し ca²x⁴=q(1−dcx²)。
    /// よって f は有限点を除き二次式。しかし s≠0 を固定し y の二次係数を
    /// 比べると b²s²=ds、像の無限性に矛盾。従って非零移動がある。
    /// L は bs 倍に閉じ、上記 c x² の式の分母を整数倍で払えば固定の
    /// 非零有理数倍の x² 倍に全 x で閉じる。差により L=R、F=f−f(0) は加法的。
    /// F(bst)=dsF(t)。F(rt)=λ(r)F(t) となる倍率 r は部分環をなし、
    /// 同じ c x² の議論から R 全体。F/F(1) は加法的かつ乗法的なので恒等。
    ///
    /// (III) G=a x²,H=c f(x)²,c≠−d。非定数なら像は無限。
    /// 有限なら非零 s 毎に S=c s²+ds S なので径より ds=±1。
    /// +1 は非零移動なので不可。S={0,−1/d} なら c=−d で除外。
    /// c s²=q(1−ds) が全非零 s で成立し得ないので (h,k)∈Γ,k≠0 を得る。
    /// r=f(z)≠0,br≠1 を固定し T_x と T_z の交換子の横成分
    /// D(x)=a(1−br)x²−a(1−bs)z²∈L。任意の x に対し x+nh の像は
    /// s+nk だから十分大きい整数 n で D(x+(n+1)h)−D(x+nh)∈L。
    /// これは n の一次式、従って n=0 の値も L に入り、x の非定数一次式なので
    /// L=R。加法的 F に対し y=0 での式を ±x で加え x=0 の2倍を引くと
    /// aF(x²)=cF(x)²。半直線で符号一定の加法関数は線形。
    pub fn affine_dilation(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise, target)?;
        if cl.nvars() != 2 || cl.lits().len() != 1 || cl.lits()[0].rel() != Rel::Eq
            || !Self::dilation_form(cl.lits()[0].poly())
        {
            return Err("像による倍率の条件外".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineDilation { premise }))
    }

    fn dilation_form(p: &Poly) -> bool {
        let extract = |q: &Poly, w: &Poly, j: u32| {
            let c = q.terms().iter().find(|(m,_)| *m == w.terms()[0].0)?.1.clone();
            let rem = q.sub(&w.scale(&c));
            (!rem.vars().contains(&j)).then_some((c,rem))
        };
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)] = m.factors() else { continue };
            if arg.vars().len()!=2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y)=(Poly::var(i),Poly::var(j));
                let (fx,fy)=(Poly::f(x.clone()),Poly::f(y.clone()));
                let Some((d,h))=extract(&rhs,&fx.mul(&fy),j) else { continue };
                let sq=h.monic()==x.pow(2);
                if let Some((_,g))=extract(arg,&x.mul(&fy),j) {
                    if sq && (g.monic()==x.pow(2) || g.monic()==fx.pow(2)) { return true; }
                }
                if let Some((_,g))=extract(arg,&fx.mul(&y),j) {
                    let plain=g.monic()==x.pow(2);
                    if sq && (plain || g.terms().iter().all(|(u,_)| {
                        u.factors().iter().any(|(a,_)| matches!(a,Atom::F(z) if **z==x))
                    })) { return true; }
                    if plain && h.monic()==fx.pow(2) && h.leading_coeff()!=Some(&(-d)) {
                        return true;
                    }
                }
            }
        }
        false
    }


    /// x≠0 で t=xy とする。a,b,c,d は非零有理数。
    /// (I) f(a x f(x)+b f(t))=c x²+d f(t)。t=0 として
    /// 像は c(0,∞)+d f(0) を含む。よって全ての x≠0 から傾き d/b の
    /// アフィンな半直線を得る。重なりより c x²−(d/b)a x f(x) は一定。
    /// f(x)=m x+n/x (x≠0,m≠0) が半直線上アフィンなので n=0。
    /// t を動かし引数0を実現すれば f(0)=0。
    ///
    /// (II) f(a f(x)²+b t)=c x f(x)+d f(t)。Q(x,s)=(a s²,c xs)。
    /// x≠0 に限ったグラフ上の Q の差は全てグラフの平行移動群 Γ に入る。
    /// Q が一定なら f は原点以外で零、原式の x=0 から f(0)=0。
    /// そうでなければ任意のグラフ点 v と非零 w=(h,k)∈Γ に対し h≠0、
    /// 十分大きい整数 n で Q(v+(n+1)w)−Q(v+(n−1)w)∈Γ。n の一次式だから
    /// n=0 でも成立。従って T_v=[[0,4a v₂],[2c v₂,2c v₁]] は Γ を保つ。
    /// グラフが直線でないなら独立な u,v に対し E=[T_u,T_v] は可逆な非対角行列
    /// （対角成分零）。直接計算で E T_z E + E² T_z = −det(E)·2c z₁ I。
    /// 任意の実数倍に閉じた非自明な Γ があるのでグラフは直線。
    pub fn affine_punctured(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise,target)?;
        if cl.nvars()!=2 || cl.lits().len()!=1 || cl.lits()[0].rel()!=Rel::Eq
            || !Self::punctured_form(cl.lits()[0].poly())
        {
            return Err("原点を除く積移動の条件外".into());
        }
        let x=Poly::var(0);
        let f0=Poly::f(Poly::zero());
        let slope=Poly::f(Poly::one()).sub(&f0);
        let eq=Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out=Clause::new(1,vec![Lit::eq(eq)])?;
        Ok(self.push(out,target,Rule::AffinePunctured { premise }))
    }

    /// f(a x f(x)+b f(y)^2)=c R(x)+d y², a,b,c,d>0.
    /// x=0 gives f(b f(y)²)=C+d y² with C=cR(0). Thus f([0,∞))
    /// contains [C,∞), so b f(y)² covers a whole tail. On that tail f≥C
    /// and f(u+H)=f(u)+K for H=a x f(x), K=cR(x)−C.
    /// For R=x², f(x)² or f(x²), K covers a whole positive tail.
    /// K>0 forces H>0 (otherwise take arbitrarily many backwards steps).
    /// Any two such steps have equal slope: take n lower-slope steps and
    /// undo as many higher-slope steps as possible while staying in the
    /// tail. The result tends below C if the slopes differ. Hence all
    /// sufficiently large H occur with one slope m>0, and f(u)=mu+n
    /// on a tail. Comparing linear and constant terms in f(b f(y)²)
    /// gives n=C=0. Now all u≥0 are covered; one large step gives
    /// f(u)=mu there. Thus f(y)²=m²y², and ma x f(x)=cR(x) by taking
    /// u large. R is now a positive constant times x², so f is linear.
    pub fn linear_tail(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl = self.premise(premise, target)?;
        if cl.nvars()!=2 || cl.lits().len()!=1 || cl.lits()[0].rel()!=Rel::Eq
            || !Self::tail_form(cl.lits()[0].poly())
        {
            return Err("平方像の半直線の条件外".into());
        }
        let x=Poly::var(0);
        let eq=Poly::f(x.clone()).sub(&Poly::f(Poly::one()).mul(&x));
        let out=Clause::new(1,vec![Lit::eq(eq)])?;
        Ok(self.push(out,target,Rule::LinearTail { premise }))
    }

    fn tail_form(p:&Poly) -> bool {
        let pair=|q:&Poly,a:&Poly,b:&Poly| {
            q.terms().len()==2 && q.terms().iter().all(|(m,c)| {
                c.is_positive() && (*m==a.terms()[0].0 || *m==b.terms()[0].0)
            })
        };
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)] = m.factors() else { continue };
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y)=(Poly::var(i),Poly::var(j));
                let fx=Poly::f(x.clone());
                if pair(arg,&x.mul(&fx),&Poly::f(y.clone()).pow(2))
                    && [x.pow(2),fx.pow(2),Poly::f(x.pow(2))].iter()
                        .any(|v| pair(&rhs,v,&y.pow(2))) { return true; }
            }
        }
        false
    }

    /// f(a x f(x)+b f(P))=c x f(x)+d P, abcd≠0. P is polynomial,
    /// linear in y with nonzero polynomial coefficient. Outside finitely
    /// many x, P varies freely, proving f bijective. Put r=c/a and
    /// H={h:f(t+h)=f(t)+rh for all t}. Differences of a x f(x) for
    /// good x lie in H by surjectivity. H=0 would force f(x)=k/x
    /// cofinitely (k≠0), impossible since k/(ak+bk/t)≠ck+dt as functions.
    /// M={m:mH⊆H} is a unital ring. For h∈H subtract values of a x f(x)
    /// at x+(n±1)h. The result 2ah(rx+f(x)+2nrh) is in H for all
    /// sufficiently large integers n, hence also n=0 by taking differences.
    /// Thus 2a(rx+f(x))∈M and 4ch∈M. In particular 2af(0)∈M.
    /// For h∈H outside the finite exceptions, take h and 2h both good:
    /// 4ac(2h f(2h)−h f(h))∈M and 16ac h f(h)∈M since 4ch and
    /// 2af(0) belong to M. Hence 16ac x f(x)∈M on all good x.
    /// Every 4cx there satisfies a monic quadratic over M (sum and
    /// product with 4af(x)); adding integer shifts covers the exceptions.
    /// Then M is a field by integrality of inverses. If proper, completing
    /// a square gives u>0 outside M with u²∈M. M(√u)=M(u) by degree,
    /// impossible as conjugation would send a square to −u. Thus H=R.
    pub fn affine_cofinite(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || cl.lits().len()!=1 || cl.lits()[0].rel()!=Rel::Eq
            || !Self::cofinite_form(cl.lits()[0].poly())
        {
            return Err("有限例外つき混合移動の条件外".into());
        }
        let x=Poly::var(0);
        let f0=Poly::f(Poly::zero());
        let eq=Poly::f(x.clone()).sub(&Poly::f(Poly::one()).sub(&f0).mul(&x)).sub(&f0);
        let out=Clause::new(1,vec![Lit::eq(eq)])?;
        Ok(self.push(out,target,Rule::AffineCofinite { premise }))
    }

    fn cofinite_form(p:&Poly) -> bool {
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)] = m.factors() else { continue };
            if arg.terms().len()!=2 { continue; }
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let mix=x.mul(&Poly::f(x.clone()));
                if !arg.terms().iter().any(|(u,_)| *u==mix.terms()[0].0) { continue; }
                let Some((_,c))=rhs.terms().iter().find(|(u,_)| *u==mix.terms()[0].0)
                    else { continue };
                let rest=rhs.sub(&mix.scale(c));
                for (u,_) in arg.terms() {
                    let [(Atom::F(t),1)]=u.factors() else { continue };
                    if t.has_f() || t.has_inv() || !t.consts().is_empty()
                        || !t.vars().contains(&j) || t.terms().iter().any(|(v,_)|
                            v.factors().iter().any(|(a,e)| *a==Atom::Var(j) && *e>1))
                    { continue; }
                    if !rest.is_zero() && rest.monic()==t.monic() { return true; }
                }
            }
        }
        false
    }

    /// Recognize f(P+aR)=f(P)+cS, with R,S respectively x f(x),x f(x)
    /// or f(x)^2,x^2. P=A(x)+b*x^k*y (k>=0,b!=0), so it ranges over
    /// the entire line for each x!=0. Return only rational coefficients.
    fn shift_pair(&self, target:BranchId, premise:Fact, mixed:bool)->R<(Q,Q)> {
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)]=m.factors() else {continue};
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let fx=Poly::f(x.clone());
                let (r,s)=if mixed {
                    (x.mul(&fx),x.mul(&fx))
                } else {(fx.pow(2),x.pow(2))};
                let Some((_,a))=arg.terms().iter().find(|(u,_)|*u==r.terms()[0].0) else {continue};
                let t=arg.sub(&r.scale(a));
                if t.has_f() || t.has_inv() || !t.consts().is_empty() {continue;}
                let mut ys=t.terms().iter().flat_map(|(u,_)|u.factors()).filter(|(v,_)|*v==Atom::Var(j));
                if !matches!(ys.next(),Some((_,1))) || ys.next().is_some() {continue;}
                let rest=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam))).sub(&Poly::f(t));
                if let [(u,c)]=rest.terms() {
                    if *u==s.terms()[0].0 {return Ok((a.clone(),c.clone()));}
                }
            }
        }
        Err("自由な平行移動の条件外".into())
    }

    pub fn mixed_slope(&self, target:BranchId, premise:Fact)->R<Q> {
        let (a,c)=self.shift_pair(target,premise,true)?;
        Ok(c/a)
    }

    /// H={h: f(t+h)=f(t)+rh for all t}, r=c/a. For every x, axf(x)
    /// is in H (trivial at 0). The witness makes H nonzero. As in
    /// AffineOrbit, M={m:mH⊆H} contains 2a(f(x)+rx) by taking x±h,
    /// hence 4ch for h∈H. Thus 2cx and 2af(x) have sum and product
    /// in M. Every real has degree ≤2 and is integral over M, whence
    /// M is a field (use the integral equation for each inverse).
    /// A proper M gives u>0 outside M with u² in M by completing a
    /// square. M(√u)=M(u) by degree, contradicting conjugation u↦-u
    /// since u is a square there. Hence H=R.
    pub fn mixed_shift(&mut self,target:BranchId,premise:Fact,witness:[Fact;2],id:u32)->R<Fact>{
        let r=self.mixed_slope(target,premise)?;
        let w=Poly::cnst(id);
        let nz=Clause::new(0,vec![Lit::ne(w.clone())])?;
        let nf=Clause::new(0,vec![Lit::ne(Poly::f(w))])?;
        let h=self.premise(witness[0],target)?;
        let k=self.premise(witness[1],target)?;
        if !((*h==nz && *k==nf)||(*h==nf && *k==nz)) {
            return Err("非零点での非零値の証人がない".into());
        }
        let x=Poly::var(0);
        let g=x.scale(&r).add(&Poly::f(Poly::zero()));
        let out=Clause::new(1,vec![Lit::eq(Poly::f(x).sub(&g))])?;
        Ok(self.push(out,target,Rule::MixedShift{premise,witness}))
    }

    /// The translation group of the graph contains (af(x)^2,cx²)
    /// for every x!=0, hence its vertical projection is all of R.
    /// For (h,k) in the group, take x±nh and subtract to obtain
    /// n*(4af(x)k,4cxh) in the group for all sufficiently large
    /// integers n. Consecutive differences remove n. As f is not
    /// identically zero and k is arbitrary, the first projection
    /// is all of R too: f=F+z with F additive, onto. Thus
    /// a F(f(x)^2)=cx². Subtract at ±x: F(4z F(x))=0 implies z=0.
    /// Polarization gives F(F(x)F(y))=(c/a)xy; F is injective, and
    /// y=1 yields F(x)F(y)=F(xy)F(1). A normalized real field
    /// endomorphism preserves positive squares and fixes Q, hence R.
    pub fn polar_shift(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.shift_pair(target,premise,false)?;
        self.linear_consequence(target,Rule::PolarShift{premise})
    }

    /// f(a f(x)(x+y)) = W(x)+d f(x)f(y), W=c x f(x) or c f(bx²).
    /// The proof, including the zero-slope and commuting cases, is in
    /// docs/TACTICS.md (SupportAction). Only infer affinity; candidate
    /// coefficients and sufficiency must still be checked independently.
    pub fn support_action(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)]=m.factors() else {continue};
            if arg.terms().len()!=2 {continue;}
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let y=Poly::var(j);
                let fx=Poly::f(x.clone());
                let a=&arg.terms()[0].1;
                if !a.is_positive() || **arg!=fx.mul(&x.add(&y)).scale(a) {continue;}
                let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
                let product=fx.mul(&Poly::f(y));
                let Some((_,d))=rhs.terms().iter().find(|(u,_)|*u==product.terms()[0].0)
                    else {continue};
                if !d.is_positive() {continue;}
                let rest=rhs.sub(&product.scale(d));
                let [(u,c)]=rest.terms() else {continue};
                if !c.is_positive() {continue;}
                let square=matches!(u.factors(),[(Atom::F(t),1)]
                    if t.terms().len()==1 && t.terms()[0].1.is_positive() &&
                        t.terms()[0].0==x.pow(2).terms()[0].0);
                // A singleton negative support is possible at 2a=d.
                if square && a+a==*d {continue;}
                if square || *u==x.mul(&fx).terms()[0].0 {
                    let z=Poly::f(Poly::zero());
                    let slope=Poly::f(Poly::one()).sub(&z);
                    let v=Poly::var(0);
                    let diff=Poly::f(v.clone()).sub(&slope.mul(&v)).sub(&z);
                    let out=Clause::new(1,vec![Lit::eq(diff)])?;
                    return Ok(self.push(out,target,Rule::SupportAction{premise,square}));
                }
            }
        }
        Err("台上のアフィン作用の条件外".into())
    }

    /// f(a x f(y))=d (y f(bx)+f(bxy)), a,b,d nonzero.
    /// See docs/TACTICS.md: comparing y and its reciprocal forces
    /// every nonzero scalar to act on the range by a dilation.
    pub fn reciprocal_scale(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)]=m.factors() else {continue};
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let y=Poly::var(j);
                if arg.terms().len()!=1 || arg.monic()!=x.mul(&Poly::f(y.clone())) {continue;}
                let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
                if rhs.terms().len()!=2 {continue;}
                for (u,d) in rhs.terms() {
                    let [(Atom::F(t),1)]=u.factors() else {continue};
                    if t.terms().len()!=1 || t.monic()!=x.mul(&y) {continue;}
                    let bx=x.scale(&t.terms()[0].1);
                    if rhs==Poly::f((**t).clone()).add(&y.mul(&Poly::f(bx))).scale(d) {
                        return self.linear_consequence(target,Rule::ReciprocalScale{premise});
                    }
                }
            }
        }
        Err("逆数による倍率の条件外".into())
    }

    fn linear_consequence(&mut self,target:BranchId,rule:Rule)->R<Fact>{
        let x=Poly::var(0);
        let eq=Poly::f(x.clone()).sub(&Poly::f(Poly::one()).mul(&x));
        Ok(self.push(Clause::new(1,vec![Lit::eq(eq)])?,target,rule))
    }

    /// f(a x²+b f(y)²)=c x f(x)+d y f(y); positive coefficients.
    /// With z=f(0), f(bz²)=0 and hence y=bz² gives f(a x²)=c x f(x).
    /// Thus z=0, f is odd. For r=sqrt(b/a), c r f(r f(y))=dy when
    /// f(y)!=0. Thus f is injective on its nonzero support. If this
    /// is nonempty, choose h=b f(y)² with f(h)!=0. On t>=0 we have
    /// f(t+h)=f(t)+f(h), so f(t)=0 forces t=0 by injectivity there.
    /// The formula for f(r f(y)) now gives surjectivity; every h>=0
    /// occurs and oddness yields additivity. a f(x²)=c x f(x)
    /// gives a=c at x=1, and polarization at x+1 gives linearity.
    pub fn square_support(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        let pair=|q:&Poly,r:Poly,s:Poly|q.terms().len()==2 && q.terms().iter().all(
            |(u,c)|c.is_positive() && (*u==r.terms()[0].0 || *u==s.terms()[0].0));
        for (u,lam) in p.terms() {
            let [(Atom::F(arg),1)]=u.factors() else {continue};
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y)=(Poly::var(i),Poly::var(j));
                let (fx,fy)=(Poly::f(x.clone()),Poly::f(y.clone()));
                if pair(arg,x.pow(2),fy.pow(2)) && pair(&rhs,x.mul(&fx),y.mul(&fy)){
                    return self.linear_consequence(target,Rule::SquareSupport{premise});
                }
            }
        }
        Err("平方支持の条件外".into())
    }

    /// f(W(x,y))=c W(y,x), c!=0. Write g=f/c, U=x+g(x).
    /// W(x,y)=U(x)(a y+b f(y)+d)+p y+q f(y)+r, a!=bc.
    /// Every output w of W satisfies g(g(w))=w. Thus U(w)=U(g(w));
    /// W(w,y)=W(g(w),y), so also W(y,w)=W(y,g(w)). Subtraction gives
    /// (w-g(w))*((a-bc)U(y)+p-qc)=0. Either U is constant or W is
    /// symmetric. In the latter case subtract the symmetry identities
    /// at y=1 and y=0: the coefficient of f(x) is a/c-b!=0 and
    /// the other terms are affine in x, proving the same conclusion
    /// (f affine). No division by any unknown function value.
    pub fn graph_transpose(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let poly=cl.lits()[0].poly();
        for (m,lam) in poly.terms() {
            let [(Atom::F(w),1)]=m.factors() else {continue};
            if w.terms().len()<2 {continue;}
            let v=w.subst_vars(&[Poly::var(1),Poly::var(0)]);
            let rhs=Poly::f((**w).clone()).sub(&poly.scale(&(Q::one()/lam)));
            if rhs.terms().len()!=v.terms().len() {continue;}
            let c=&rhs.terms()[0].1/&v.terms()[0].1;
            if rhs!=v.scale(&c) {continue;}
            let coeff=|t:&Poly| w.terms().iter().find(|(u,_)|*u==t.terms()[0].0)
                .map(|(_,k)|k.clone()).unwrap_or_else(Q::zero);
            for (i,j) in [(0,1),(1,0)] {
                let (x,y)=(Poly::var(i),Poly::var(j));
                let (fx,fy)=(Poly::f(x.clone()),Poly::f(y.clone()));
                let a=coeff(&x.mul(&y));
                let b=coeff(&x.mul(&fy));
                if a==&b*&c {continue;}
                let u=x.add(&fx.scale(&(Q::one()/&c)));
                let h=y.scale(&a).add(&fy.scale(&b)).add(&Poly::constant(coeff(&x)));
                let candidate=u.mul(&h).add(&y.scale(&coeff(&y))).add(&fy.scale(&coeff(&fy)))
                    .add(&Poly::constant(coeff(&Poly::one())));
                if candidate!=**w {continue;}
                let t=Poly::var(0);
                let z=Poly::f(Poly::zero());
                let eq=Poly::f(t.clone()).sub(&Poly::f(Poly::one()).sub(&z).mul(&t)).sub(&z);
                let out=Clause::new(1,vec![Lit::eq(eq)])?;
                return Ok(self.push(out,target,Rule::GraphTranspose{premise}));
            }
        }
        Err("グラフ転置の条件外".into())
    }

    /// Two square slices on a ray. All coefficients below positive.
    /// R: f(a x f(x)+b f(T))=c x²+T/b, T=k y^(2n) runs over [0,∞).
    /// Write g=bf, A=a/b,C=bc. g(g(t))=t for t≥0. At x=g(0),t=0
    /// obtain g(0)=0. At t=0 compare x=s≥0 and x=g(s):
    /// g(s)²=s². If arbitrarily large s are fixed, C=A (evaluate
    /// at x=s,t=0), and no t>0 can map to -t since the positive
    /// argument A s²-t would have output A s²+t. Thus g fixes the
    /// positive ray. Otherwise g(t)=-t on a positive tail and by
    /// involution also on a negative tail. In either case take t
    /// large for arbitrary x to get g(x)=±Cx/A for x!=0.
    ///
    /// T: f(a f(x)²+b x f(y))=c x²+f(kxy). z=f(0) gives f(az²)=z,
    /// so replacing y=0 by az² forces z=0 (otherwise f constant).
    /// f(a f(x)²)=cx², hence the image contains [0,∞). x=1/k
    /// gives a line of slope m=k/b on a positive tail. Applying
    /// f(a f(x)²)=cx² on that tail gives c=am³ and zero intercept.
    /// Taking y large for fixed positive x now gives f(x)²=m²x²;
    /// f is nonnegative on [0,∞) as a f(x)² covers it. Therefore
    /// |f(x)|=m|x| everywhere. For x<0 set y=-a m² x/b >0; the
    /// outer argument vanishes, giving f(-a m³ x²)=-cx².
    pub fn ray_composition(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        let coef=|q:&Poly,v:&Poly|q.terms().iter().find(|(u,c)|*u==v.terms()[0].0&&c.is_positive()).map(|(_,c)|c.clone());
        for (u,lam) in p.terms() {
            let [(Atom::F(arg),1)]=u.factors() else {continue};
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            if arg.terms().len()!=2 || rhs.terms().len()!=2 {continue;}
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let y=Poly::var(j);
                let fx=Poly::f(x.clone());
                let Some(c)=coef(&rhs,&x.pow(2)) else {continue};
                let rest=rhs.sub(&x.pow(2).scale(&c));
                if coef(arg,&x.mul(&fx)).is_some(){
                    for (v,b) in arg.terms(){
                        let [(Atom::F(t),1)]=v.factors() else {continue};
                        let [(w,k)]=t.terms() else {continue};
                        let [(Atom::Var(l),e)]=w.factors() else {continue};
                        if *l==j && *e>0 && e%2==0 && b.is_positive() && k.is_positive() && rest.scale(b)==**t {
                            return self.linear_consequence(target,Rule::RayComposition{premise,transport:false});
                        }
                    }
                }
                if coef(arg,&fx.pow(2)).is_some() && coef(arg,&x.mul(&Poly::f(y))).is_some() {
                    let [(w,d)]=rest.terms() else {continue};
                    let [(Atom::F(t),1)]=w.factors() else {continue};
                    if d.is_one() && t.terms().len()==1 && coef(t,&Poly::var(0).mul(&Poly::var(1))).is_some(){
                        return self.linear_consequence(target,Rule::RayComposition{premise,transport:true});
                    }
                }
            }
        }
        Err("半直線合成の条件外".into())
    }

    /// Return the forced positive slope, not a proven fact. kxy is the
    /// argument of the inner function, a,b,c,d,k>0. The supported triples
    /// (input, output, balance condition) are:
    /// A: a x²+b f(kxy), c x²+d f(x)f(y), m=c/a, d=bk
    /// B: a x²+b f(x)f(y), c x²+d f(kxy), m=c/a, dk=bm²
    /// C: a f(x)²+b f(kxy), c x²+d f(x)f(y), m=c/k, am²=k, d=bk.
    pub fn signed_slope(&self, target:BranchId, premise:Fact) -> R<Q> {
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq {
            return Err("二変数単位等式でない".into());
        }
        let p=cl.lits()[0].poly();
        let coef=|v:&Poly,w:&Poly| v.terms().iter()
            .find(|(m,c)| *m==w.terms()[0].0 && c.is_positive()).map(|(_,c)|c.clone());
        let xy=Poly::var(0).mul(&Poly::var(1));
        let prod=Poly::f(Poly::var(0)).mul(&Poly::f(Poly::var(1)));
        for (term,lam) in p.terms() {
            let [(Atom::F(arg),1)]=term.factors() else {continue};
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            if arg.terms().len()!=2 || rhs.terms().len()!=2 {continue;}
            for (u,_) in arg.terms().iter().chain(rhs.terms()) {
                let [(Atom::F(t),1)]=u.factors() else {continue};
                if t.terms().len()!=1 {continue;}
                let Some(k)=coef(t,&xy) else {continue};
                let ft=Poly::f((**t).clone());
                for i in 0..2 {
                    let sq=Poly::var(i).pow(2);
                    let Some(c)=coef(&rhs,&sq) else {continue};
                    if let (Some(b),Some(d))=(coef(arg,&ft),coef(&rhs,&prod)) {
                        if d!=b*&k {continue;}
                        if let Some(a)=coef(arg,&sq) {return Ok(c/a);}
                        if let Some(a)=coef(arg,&Poly::f(Poly::var(i)).pow(2)) {
                            let m=c/&k;
                            if a*&m*&m==k {return Ok(m);}
                        }
                    } else if let (Some(a),Some(b),Some(d))=
                        (coef(arg,&sq),coef(arg,&prod),coef(&rhs,&ft)) {
                        let m=c/a;
                        if d*&k==b*&m*&m {return Ok(m);}
                    }
                }
            }
        }
        Err("半直線の積の条件外".into())
    }

    /// A,C: x=0 implies f(0)=0 by nonconstancy. In B, if f(0)≠0,
    /// y=0 gives a positive tail in the image. Thus x=0 gives the
    /// constant d f(0) on a tail with sign f(0). For positive f(0) use
    /// large positive x,y to contradict the c x² term. For negative f(0)
    /// fix two large negative x of distinct magnitudes and take y>0 with
    /// arbitrarily large f(y): both kxy and the outer argument are in the
    /// constant tail for both x, again impossible.
    ///
    /// A,B: y=0 gives f(t)=mt on t≥0. C: f(a f(x)²)=cx², so f maps
    /// [0,∞) onto itself bijectively (first onto at least that ray,
    /// then a f(x)² covers it). For each x>0 let y range over that ray:
    /// f maps [a f(x)²,∞) onto [cx²,∞), so is increasing on the ray.
    /// g(t)=a f(t)² satisfies g(g(t))=k³ t⁴; hence g(1/k)=1/k.
    /// x=1/k gives f(t)=mt for t≥1/k. For any y>0 take x large
    /// so x,kxy and the outer argument are all there, giving f(y)=my.
    ///
    /// A,C: negative pairs now give f(x)f(y)=m²xy (in C compare ±x
    /// in f(a f(x)²)=cx² first). B: x=y negative gives f(x)²=m²x².
    /// For any negative pair, the absolute value of the left side
    /// equals the positive right side only with matching slope signs.
    /// Thus f(-1) distinguishes the two possible global formulas.
    pub fn signed_ray(&mut self,target:BranchId,premise:Fact,sign:Fact)->R<Vec<Fact>> {
        let m=self.signed_slope(target,premise)?;
        let z=Poly::f(Poly::int(-1)).add(&Poly::constant(m.clone()));
        let h=self.premise(sign,target)?;
        let x=Poly::var(0);
        let fx=Poly::f(x.clone());
        let line=fx.sub(&x.scale(&m));
        let clauses=if *h==Clause::new(0,vec![Lit::eq(z.clone())])? {
            vec![Clause::new(1,vec![Lit::eq(line)])?]
        } else if *h==Clause::new(0,vec![Lit::ne(z)])? {
            vec![
                Clause::new(1,vec![Lit::ge(x.clone()),Lit::eq(fx.add(&x.scale(&m)))])?,
                Clause::new(0,vec![Lit::eq(Poly::f(Poly::zero()))])?,
                Clause::new(1,vec![Lit::ge(x.neg()),Lit::eq(line)])?,
            ]
        } else {return Err("負側の傾きを決める前提でない".into());};
        Ok(clauses.into_iter().map(|c|self.push(c,target,Rule::SignedRay{premise,sign})).collect())
    }

    /// f(G(x)+b f(P(x)y))=c f(x)+d x f(y) for nonconstant G and
    /// P(1)=1. As for AffineImage, a proper nonsingleton image forces
    /// c f(x)=p(1−dx) for all x≠0. The image is infinite by the
    /// arbitrary nonzero slopes; hence p≠0. Since it omits p and
    /// contains every value except possibly p/c, c=1. Fix any x≠0
    /// with P(x)≠0. Substitute that affine formula for all but finitely
    /// many y. Comparing constant terms gives G(x)+bp=0, impossible
    /// for a nonconstant polynomial. Thus unless constant, f is onto,
    /// and x=1 gives an affine identity on the entire real line.
    pub fn affine_transport(&mut self,target:BranchId,premise:Fact)->R<Fact>{
        self.check_branch(target)?;
        let cl=self.premise(premise,target)?;
        if cl.nvars()!=2 || !cl.is_unit() || cl.lits()[0].rel()!=Rel::Eq
            || !Self::transport_form(cl.lits()[0].poly()) {
            return Err("積による像変換の条件外".into());
        }
        let x=Poly::var(0);
        let z=Poly::f(Poly::zero());
        let eq=Poly::f(x.clone()).sub(&Poly::f(Poly::one()).sub(&z).mul(&x)).sub(&z);
        let c=Clause::new(1,vec![Lit::eq(eq)])?;
        Ok(self.push(c,target,Rule::AffineTransport{premise}))
    }

    fn transport_form(p:&Poly)->bool{
        for (m,lam) in p.terms(){
            let [(Atom::F(arg),1)]=m.factors() else {continue};
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            if rhs.terms().len()!=2 {continue;}
            for (i,j) in [(0,1),(1,0)] {
                let x=Poly::var(i);
                let y=Poly::var(j);
                let fx=Poly::f(x.clone());
                let v=x.mul(&Poly::f(y.clone()));
                if !rhs.terms().iter().all(|(u,_)|*u==fx.terms()[0].0 || *u==v.terms()[0].0){continue;}
                for (u,b) in arg.terms(){
                    let [(Atom::F(t),1)]=u.factors() else {continue};
                    let g=arg.sub(&Poly::f((**t).clone()).scale(b));
                    if g.has_f() || g.has_inv() || !g.consts().is_empty()
                        || !g.vars().contains(&i) || g.vars().contains(&j)
                        || t.has_f() || t.has_inv() || !t.consts().is_empty() {continue;}
                    let mut sub=vec![Poly::one();2];
                    sub[j as usize]=y.clone();
                    if t.subst_vars(&sub)==y && t.terms().iter().all(|(q,_)|
                        q.factors().iter().any(|(a,e)| *a==Atom::Var(j) && *e==1))
                    {return true;}
                }
            }
        }
        false
    }


    fn punctured_form(p:&Poly) -> bool {
        let pair=|q:&Poly,a:&Poly,b:&Poly| {
            q.terms().len()==2 && q.terms().iter().all(|(m,_)| {
                *m==a.terms()[0].0 || *m==b.terms()[0].0
            })
        };
        for (m,lam) in p.terms() {
            let [(Atom::F(arg),1)] = m.factors() else { continue };
            if arg.terms().len()!=2 { continue; }
            let rhs=Poly::f((**arg).clone()).sub(&p.scale(&(Q::one()/lam)));
            let t=Poly::var(0).mul(&Poly::var(1));
            let ft=Poly::f(t.clone());
            for i in 0..2 {
                let x=Poly::var(i);
                let fx=Poly::f(x.clone());
                let mix=x.mul(&fx);
                if pair(arg,&mix,&ft) && pair(&rhs,&x.pow(2),&ft)
                    || pair(arg,&fx.pow(2),&t) && pair(&rhs,&mix,&ft)
                {
                    return true;
                }
            }
        }
        false
    }


    fn orbit_form(p: &Poly) -> bool {
        // y を含む項を余さず抽出し、残りには y を許さない。
        let split = |q: &Poly, y: &Poly, j: u32| {
            let fy = Poly::f(y.clone());
            let mut rest = q.clone();
            let co = [y.pow(2), y.mul(&fy), fy.pow(2)].map(|w| {
                let r = q.terms().iter().find(|(m,_)| *m == w.terms()[0].0)
                    .map_or_else(Q::zero, |(_,v)| v.clone());
                rest = rest.sub(&w.scale(&r));
                r
            });
            (!rest.vars().contains(&j)).then_some((co, rest))
        };
        let linear = |q: &Poly, w: &Poly| {
            let mut it = q.terms().iter().filter(|(m,_)| m.factors().iter().any(|(a,_)| a.has_var()));
            it.next().is_some_and(|(m,_)| *m == w.terms()[0].0) && it.next().is_none()
        };
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.vars().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one() / lam)));
            for (i,j) in [(0,1),(1,0)] {
                let (x,y) = (Poly::var(i),Poly::var(j));
                let Some(([a,b,c],v)) = split(arg,&y,j) else { continue };
                let Some(([d,e,g],w)) = split(&rhs,&y,j) else { continue };
                let mix = a.is_zero() && !b.is_zero() && c.is_zero();
                let sq = !d.is_zero() && e.is_zero() && g.is_zero();
                if mix && sq && v.monic() == x.pow(2) { return true; }
                let bij = linear(&v,&Poly::f(x.clone())) && linear(&w,&x);
                if bij && mix && d.is_zero() && !e.is_zero() && g.is_zero() { return true; }
                if !bij && !linear(&v,&x) { continue; }
                let square = |l:&Q,m:&Q,n:&Q| m.is_zero() && (l.is_zero() != n.is_zero());
                if !square(&a,&b,&c) && !square(&d,&e,&g) { continue; }
                // 極化行列 A=[[2a,b],[2d,e]], B'=[[b,2c],[e,2g]]（共通因子2を省略）。
                let aa = &a+&a;
                let cc = &c+&c;
                let dd = &d+&d;
                let gg = &g+&g;
                let tx = &aa+&e;
                let ty = &b+&gg;
                if !((!tx.is_zero() && ty.is_zero()) || (tx.is_zero() && !ty.is_zero() && (sq || bij))) {
                    continue;
                }
                let h = &b*&e-&cc*&dd;
                let k = &cc*(&aa-&e)+&b*(&gg-&b);
                let l = &dd*(&b-&gg)+&e*(&e-&aa);
                if !(&h*&h+k*l).is_zero() { return true; }
            }
        }
        false
    }

    fn square_shift_form(p: &Poly) -> bool {
        // 正規形では各項の係数は非零有理数。閉じた加数以外は正確に
        // 指定の二つの単項式だけを許す（別の因子や変数を含む項は拒否）。
        #[derive(Clone, Copy, PartialEq)]
        enum Shape { Square, ImageSquare, Mixed, OfSquare }
        use Shape::*;
        let shape = |p: &Poly, first: &Poly, v: &Poly| {
            let mut terms = p.terms().iter().filter(|(m, _)| m.factors().iter().any(|(a, _)| a.has_var()));
            let m = &terms.next()?.0;
            let n = &terms.next()?.0;
            if terms.next().is_some() { return None; }
            let main = &first.terms()[0].0;
            let other = if m == main { n } else if n == main { m } else { return None };
            let fv = Poly::f(v.clone());
            for (kind, expr) in [(Square, v.pow(2)), (ImageSquare, fv.pow(2)),
                                 (Mixed, v.mul(&fv)), (OfSquare, Poly::f(v.pow(2)))] {
                if *other == expr.terms()[0].0 { return Some(kind); }
            }
            None
        };
        for (m, _) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.vars().len() != 2 { continue; }
            let rest = Poly::from_terms(p.terms().iter().filter(|(n, _)| n != m).cloned().collect());
            for (x, y) in [(Poly::var(0), Poly::var(1)), (Poly::var(1), Poly::var(0))] {
                let Some(a) = shape(arg, &Poly::f(x.clone()), &y) else { continue };
                let Some(b) = shape(&rest, &x, &y) else { continue };
                if matches!((a, b),
                    (Square | ImageSquare, Square | ImageSquare | Mixed) |
                    (Mixed, Square | ImageSquare) | (OfSquare, ImageSquare) | (ImageSquare, OfSquare))
                {
                    return true;
                }
            }
        }
        false
    }

    /// グラフのアフィン対称性。前提は
    /// f(a X(x) Y(y)+G(x))=b U(x) V(y)+H(x)。a,b は非零有理数。
    /// (Y,V)=(y,f(y)) または (f(y),y)、(X,U)=(x,x),(x,f(x)),(f(x),x)。
    /// 定数解は自明。非定数なら各 x で aX と bU は同時に零か同時に非零。
    /// （逆向き Y=f(y) では、U が非零になる x があるため f はまず全単射。）
    /// よって X≠U なら f(x)=0 ⇔ x=0。
    ///
    /// 順向きは (t,z)↦(aXt+G,bUz+H) が x≠0 で f のグラフをそれ自身に全単射に写す。
    /// 逆向きは t,z の交換の後で同じ写像を行う。後者では x=1 の写像の逆を先に
    /// 合成して交換を消す。すると両軸の倍率は X/X(1), U/U(1)、切片はそれぞれ
    /// G−X G(1)/X(1), H−U H(1)/U(1) になる。
    ///
    /// X=U=x で順向き a=b、または逆向きなら両倍率が同じで全非零実数を走る。
    /// この場合は AffineXY の補題そのもの（切片は任意の関数でよい）。
    /// 混合型では x 倍率側の切片 J（元の G または H）にだけ追加条件を課す:
    /// x≠0 で零にならない単項式を要求する。順向きではこの軸に倍率 1 の非自明な
    /// 平行移動と倍率 2 を選ぶと交換子はこの軸で非零のグラフ平行移動 (h,k)。
    /// 出力軸で k≠0 の場合は共役で任意の出力移動を作れ、f は全射になる。
    ///
    /// 逆向きでは非零のグラフ平行移動がないと仮定する。座標を交換しないすべての
    /// 軸別アフィン自己同型は可換（交換子は平行移動）。正規化した x=2 の写像は
    /// 両倍率が 1 と異なる（f は全単射）ので平面内に唯一の不動点 P をもつ。入力側
    /// 不動点の像を取れば P はグラフ上。可換性より P は交換なしの群の唯一の共通不動点。
    /// 元の座標交換つき写像もこの群を共役で保つので P を固定する。P が原点なら
    /// J(1)=0。それ以外では f(0)=0 と全単射性から両成分とも非零で、J(x)=P_i−c x P_j
    /// （c は対応する非零係数）はある非零 x で零。いずれも矛盾。従って非零の移動がある。
    /// 逆向きではこの移動を正規化した写像で共役する。順逆とも入力倍率は全非零実数を走り、
    /// いずれも h≠0（関数のグラフ）。共役で全入力移動が得られ、F=f−f(0) は加法的。
    /// 各入力倍率 r に対し出力倍率 s があり F(rt)=s F(t)。F(1)=0 なら F≡0 となるため、
    /// F/F(1) は加法的かつ乗法的で 1 を固定。平方を非負に写し単調、有理数の稠密性から恒等。
    pub fn affine_graph(&mut self, target: BranchId, premise: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let c = self.premise(premise, target)?;
        if c.nvars() != 2 || c.lits().len() != 1 || c.lits()[0].rel() != Rel::Eq
            || !Self::graph_form(c.lits()[0].poly())
        {
            return Err("グラフの倍率または平行移動の条件を満たさない".into());
        }
        let x = Poly::var(0);
        let f0 = Poly::f(Poly::zero());
        let slope = Poly::f(Poly::one()).sub(&f0);
        let eq = Poly::f(x.clone()).sub(&slope.mul(&x)).sub(&f0);
        let out = Clause::new(1, vec![Lit::eq(eq)])?;
        Ok(self.push(out, target, Rule::AffineGraph { premise }))
    }

    fn graph_form(p: &Poly) -> bool {
        // y に依存する部分全体が、非零定数倍の xy, x f(y), f(x)y, f(x)f(y) のいずれか。
        let part = |q: &Poly, x: &Poly, y: &Poly, j: u32| {
            let mut terms = q.terms().iter().filter(|(m, _)| {
                m.factors().iter().any(|(a, _)| Poly::from_atom(a.clone()).vars().contains(&j))
            });
            let (m, coeff) = terms.next()?;
            if terms.next().is_some() { return None; }
            for (ix, u) in [(false, x.clone()), (true, Poly::f(x.clone()))] {
                for (iy, v) in [(false, y.clone()), (true, Poly::f(y.clone()))] {
                    let uv = u.mul(&v);
                    if *m == uv.terms()[0].0 {
                        return Some((ix, iy, coeff.clone(), q.sub(&uv.scale(coeff))));
                    }
                }
            }
            None
        };
        for (m, lam) in p.terms() {
            let [(Atom::F(arg), 1)] = m.factors() else { continue };
            if arg.vars().len() != 2 { continue; }
            let rhs = Poly::f((**arg).clone()).sub(&p.scale(&(Q::one() / lam)));
            for (i, j) in [(0, 1), (1, 0)] {
                let (x, y) = (Poly::var(i), Poly::var(j));
                let Some((fx, rev, a, g)) = part(arg, &x, &y, j) else { continue };
                let Some((fu, fv, b, h)) = part(&rhs, &x, &y, j) else { continue };
                if rev == fv { continue; }
                if fx == fu {
                    if !fx && (rev || a == b) { return true; }
                    continue;
                }
                let shift = if fx { h } else { g };
                let [(mon, _)] = shift.terms() else { continue };
                let f = Poly::f(x.clone());
                let sq = Poly::f(x.pow(2));
                // 非零点では x, f(x), f(x²) はいずれも非零。非零定数も許す。
                if mon.factors().iter().all(|(atom, _)| {
                    let t = Poly::from_atom(atom.clone());
                    t == x || t == f || t == sq
                }) { return true; }
            }
        }
        false
    }


    /// 規則 AdditiveSquare（0 以上で加法的で f(x²) = x·f(x) なら 1 次関数）:
    /// 前提 add が単位等式「∀x,y. λ(f(x² + y²) − f(x²) − f(y²)) = 0」、前提 sq が単位等式「∀x. μ(f(x²) − x·f(x)) = 0」
    /// （λ, μ は 0 でない有理数）なら「∀x. f(x) − f(1)·x = 0」。
    /// 根拠: sq で x = 0 として f(0) = 0。add より、s, t ≥ 0 で f(s + t) = f(s) + f(t)（s = x², t = y²）。
    ///  sq を x と −x で比べて x·f(x) = f(x²) = −x·f(−x)、x ≠ 0 で f(−x) = −f(x)、f(0) = 0 なので f は奇関数。
    ///  任意の実数 u, v について f(u + v) = f(u) + f(v): u, v ≥ 0 なら add。u ≥ 0 > v で u + v ≥ 0 なら
    ///  f(u) = f((u + v) + (−v)) = f(u + v) + f(−v) = f(u + v) − f(v)。u + v < 0 なら f(−v) = f((−u − v) + u) = f(−u − v) + f(u)
    ///  から f(u + v) = −f(−u − v) = f(u) + f(v)。u, v < 0 なら奇関数性で f(u + v) = −f(−u − v) = −f(−u) − f(−v) = f(u) + f(v)。
    ///  よって f は加法的で、f(2x) = 2f(x)。sq を x + 1 で使うと
    ///  (x + 1)·f(x + 1) = f(x² + 2x + 1) = f(x²) + f(2x) + f(1) = x·f(x) + 2f(x) + f(1)。
    ///  左辺は (x + 1)(f(x) + f(1)) = x·f(x) + x·f(1) + f(x) + f(1) なので、整理して f(x) = f(1)·x。
    pub fn additive_square(&mut self, target: BranchId, add: Fact, sq: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let ca = self.premise(add, target)?.clone();
        let cs = self.premise(sq, target)?.clone();
        let x = Poly::var(0);
        let y = Poly::var(1);
        let fx2 = Poly::f(x.mul(&x));
        let fy2 = Poly::f(y.mul(&y));
        let want_add = Poly::f(x.mul(&x).add(&y.mul(&y))).sub(&fx2).sub(&fy2);
        let want_sq = fx2.sub(&x.mul(&Poly::f(x.clone())));
        let is_multiple = |c: &Clause, n: u32, w: &Poly| -> bool {
            c.nvars() == n && c.lits().len() == 1 && c.lits()[0].rel() == Rel::Eq && c.lits()[0].poly().monic() == w.monic()
        };
        if !is_multiple(&ca, 2, &want_add) {
            return Err("AdditiveSquare の前提 add は f(x² + y²) − f(x²) − f(y²) = 0 の形".into());
        }
        if !is_multiple(&cs, 1, &want_sq) {
            return Err("AdditiveSquare の前提 sq は f(x²) − x·f(x) = 0 の形".into());
        }
        let concl = Poly::f(x.clone()).sub(&Poly::f(Poly::one()).mul(&x));
        let out = Clause::new(1, vec![Lit::eq(concl)])?;
        Ok(self.push(out, target, Rule::AdditiveSquare { add, sq }))
    }

    /// p が λ(f(c·f(u)·f(v) + G) − d·v·f(u) − H)（c, d ≠ 0、G, H は v を含まない）の形か
    fn is_affine_ff_form(p: &Poly) -> bool {
        for (u, v) in [(0u32, 1u32), (1, 0)] {
            let fufv = Poly::f(Poly::var(u)).mul(&Poly::f(Poly::var(v)));
            let vfu = Poly::var(v).mul(&Poly::f(Poly::var(u)));
            for (m, lam) in p.terms() {
                if m.factors().len() != 1 || m.factors()[0].1 != 1 {
                    continue;
                }
                let arg = match &m.factors()[0].0 {
                    Atom::F(a) => (**a).clone(),
                    _ => continue,
                };
                let cc = match arg.terms().iter().find(|(mm, _)| *mm == fufv.terms()[0].0) {
                    Some((_, cc)) => cc.clone(),
                    None => continue,
                };
                let g = arg.sub(&fufv.scale(&cc));
                if g.vars().contains(&v) {
                    continue;
                }
                let q = p.scale(&(Q::one() / lam));
                let rest = q.sub(&Poly::f(arg.clone()));
                // rest = −d·v·f(u) − H
                let d = match rest.terms().iter().find(|(mm, _)| *mm == vfu.terms()[0].0) {
                    Some((_, dd)) => -dd.clone(),
                    None => continue,
                };
                if d.is_zero() {
                    continue;
                }
                let h = rest.add(&vfu.scale(&d));
                if h.vars().contains(&v) {
                    continue;
                }
                return true;
            }
        }
        false
    }

    /// p が λ(f(a·u·v + G) − a·u·f(v) − H)（G, H は v を含まない）の形なら u を返す
    fn is_affine_xy_form(p: &Poly) -> Option<u32> {
        for (u, v) in [(0u32, 1u32), (1, 0)] {
            let uv = Poly::var(u).mul(&Poly::var(v));
            for (m, lam) in p.terms() {
                if m.factors().len() != 1 || m.factors()[0].1 != 1 {
                    continue;
                }
                let arg = match &m.factors()[0].0 {
                    Atom::F(a) => (**a).clone(),
                    _ => continue,
                };
                // 引数の u·v の係数 a（0 でない有理数）
                let a = match arg.terms().iter().find(|(mm, _)| *mm == uv.terms()[0].0) {
                    Some((_, a)) => a.clone(),
                    None => continue,
                };
                let g = arg.sub(&uv.scale(&a));
                if g.vars().contains(&v) {
                    continue;
                }
                let q = p.scale(&(Q::one() / lam));
                let rest = q.sub(&Poly::f(arg.clone())).add(&Poly::var(u).mul(&Poly::f(Poly::var(v))).scale(&a));
                if rest.vars().contains(&v) {
                    continue;
                }
                return Some(u);
            }
        }
        None
    }

    /// 規則 CauchyBounded（コーシーの方程式の有界な解）:
    /// 前提 A「∀x,y. f(x+y) − f(x) − f(y) + f(0) = 0」と、前提 B「∀x. x < 0 ∨ s·(f(x) − k) ≥ 0」
    /// （s = ±1、k は変数を含まない式）から「∀x. f(x) − (f(1) − f(0))·x − f(0) = 0」。
    /// 根拠: g(x) = f(x) − f(0) とおくと A より g は加法的（g(x+y) = g(x) + g(y)）。B より g は [0, ∞) で
    /// 下に（s = −1 なら上に）有界。加法的関数は有理数倍を保ち（g(qx) = q·g(x)）、区間上で片側に有界なら
    /// g(x) = g(1)·x（ダルブーの定理: 有界性から g(1)x − g(x) が有理数倍で任意に大きくなりえないことを使う）。
    /// よって f(x) = (f(1) − f(0))x + f(0)。
    pub fn cauchy_bounded(&mut self, target: BranchId, additive: Fact, bound: Fact) -> R<Fact> {
        self.check_branch(target)?;
        let ca = self.premise(additive, target)?.clone();
        let cb = self.premise(bound, target)?.clone();
        let x = Poly::var(0);
        let y = Poly::var(1);
        let f0 = Poly::f(Poly::zero());
        let want_a = Clause::new(2, vec![Lit::eq(Poly::f(x.add(&y)).sub(&Poly::f(x.clone())).sub(&Poly::f(y.clone())).add(&f0))])?;
        if ca != want_a {
            return Err("前提 A が f(x+y) = f(x) + f(y) − f(0) の形ではない".into());
        }
        if cb.nvars() != 1 || cb.lits().len() != 2 {
            return Err("前提 B の形が違う".into());
        }
        let cond = Lit::gt(x.neg());
        let other = match (cb.lits()[0] == cond, cb.lits()[1] == cond) {
            (true, false) => &cb.lits()[1],
            (false, true) => &cb.lits()[0],
            _ => return Err("前提 B に条件 x < 0 がない".into()),
        };
        if other.rel() != Rel::Ge {
            return Err("前提 B が不等式 ≥ ではない".into());
        }
        // other.poly() = α·f(x) + (変数を含まない式)、α ≠ 0
        let fx = Atom::F(std::rc::Rc::new(x.clone()));
        let mut alpha: Option<Q> = None;
        for (m, c) in other.poly().terms() {
            if m.factors().len() == 1 && m.factors()[0] == (fx.clone(), 1) {
                alpha = Some(c.clone());
            } else if m.factors().iter().any(|(a, _)| a.has_var()) {
                return Err("前提 B の式が f(x) の 1 次式（他は定数）ではない".into());
            }
        }
        if alpha.map_or(true, |a| a.is_zero()) {
            return Err("前提 B に f(x) がない".into());
        }
        let g = Poly::f(Poly::one()).sub(&f0).mul(&x).add(&f0);
        let out = Clause::new(1, vec![Lit::eq(Poly::f(x).sub(&g))])?;
        Ok(self.push(out, target, Rule::CauchyBounded { additive, bound }))
    }

    /// 規則 ImportLemma（補題として解いた方程式への帰着）:
    /// 別の検証核 L が方程式 E' を公理として完全解決しており（すべての葉が閉じるか解の形が確定）、
    /// この枝の事実 premise の節が E' の公理の節と厳密に一致するなら、L の各葉の解の形 f(x) = g_i(x) を
    /// 変数を分けて並べた選言「∀x₁,…,x_k. f(x₁) = g₁(x₁) ∨ … ∨ f(x_k) = g_k(x_k)」が成り立つ。
    /// g_i は f の値などの閉じた原子を含んでよいが、L で導入された定数を含んではならない。区分的な解の葉は扱わない。
    /// 根拠: L の場合分けは網羅的なので、E' を満たす任意の f はある葉の仮定を満たし（定数は適当に選べる）、
    /// その葉の事実 ∀x. f(x) = g_i(x) が成り立つ。g_i は L の定数を含まないので f だけについての主張である。
    /// premise により f はこの枝で E' を満たす。
    pub fn import_lemma(&mut self, target: BranchId, premise: Fact, lemma: std::rc::Rc<Kernel>) -> R<Fact> {
        self.check_branch(target)?;
        if lemma.id == self.id {
            return Err("自分自身を補題にはできない".into());
        }
        let c = self.premise(premise, target)?.clone();
        let lax = lemma.clause(lemma.axiom).clone();
        if c != lax {
            return Err("事実が補題の方程式と一致しない".into());
        }
        let concl = lemma.conclude();
        if !concl.complete {
            return Err("補題が完全解決していない".into());
        }
        if lemma.range.is_some() { return Err("根専用の全解証明は補題にできない".into()); }
        if !concl.pw_families.is_empty() {
            return Err("区分的な解をもつ補題は扱わない".into());
        }
        if !concl.add_families.is_empty() {
            return Err("加法的な族をもつ補題は扱わない".into());
        }
        // 閉じていない葉の解の事実を集める
        let mut gs: Vec<Poly> = Vec::new();
        let mut stack = vec![ROOT];
        while let Some(b) = stack.pop() {
            if lemma.is_closed(b) {
                continue;
            }
            let r = lemma.branch(b);
            if r.children.is_empty() {
                let (f, _) = r.solution.as_ref().ok_or("解の確定していない葉がある")?;
                let lc = lemma.clause(*f);
                // ∀x. f(x) − g = 0（保存形は正規化済み）から g を取り出す
                if lc.nvars() != 1 || lc.lits().len() != 1 || lc.lits()[0].rel() != Rel::Eq {
                    return Err("葉の事実の形が違う".into());
                }
                let fx = Poly::f(Poly::var(0));
                let fxa = Atom::F(std::rc::Rc::new(Poly::var(0)));
                let p = lc.lits()[0].poly();
                let lam = p
                    .terms()
                    .iter()
                    .find(|(m, _)| m.factors().len() == 1 && m.factors()[0] == (fxa.clone(), 1))
                    .map(|(_, c)| c.clone())
                    .ok_or("葉の事実に f(x) がない")?;
                let g = fx.sub(&p.scale(&(Q::one() / lam)));
                if g.top_atoms().contains(&fxa) {
                    return Err("葉の事実の形が違う".into());
                }
                if !g.consts().is_empty() {
                    return Err("葉の解の式が補題の定数を含む".into());
                }
                if !gs.contains(&g) {
                    gs.push(g);
                }
            } else {
                stack.extend(r.children.iter().copied());
            }
        }
        let k = gs.len() as u32;
        let mut lits = Vec::new();
        for (i, g) in gs.iter().enumerate() {
            let mut s = vec![Poly::zero(); k.max(1) as usize];
            s[0] = Poly::var(i as u32);
            let gi = g.subst_vars(&s);
            lits.push(Lit::eq(Poly::f(Poly::var(i as u32)).sub(&gi)));
        }
        let out = Clause::new(k, lits)?;
        Ok(self.push(out, target, Rule::ImportLemma { premise, lemma }))
    }

    // ------------------------------------------------------------------
    // 場合分け

    fn new_child(&mut self, parent: BranchId) -> BranchId {
        let id = BranchId(self.branches.len() as u32);
        let depth = self.branches[parent.0 as usize].depth + 1;
        self.branches.push(BranchRec {
            parent: Some(parent),
            depth,
            children: vec![],
            split: None,
            hyps: vec![],
            contradiction: None,
            solution: None,
            pw_solution: None,
            add_solution: None,
            dead: false,
            merged: false,
        });
        self.branches[parent.0 as usize].children.push(id);
        id
    }

    fn check_splittable(&self, b: BranchId) -> R<()> {
        self.check_branch(b)?;
        let r = &self.branches[b.0 as usize];
        if !r.children.is_empty() {
            return Err("この枝は既に場合分けされている".into());
        }
        if r.is_settled() {
            return Err("この枝は既に解が確定している".into());
        }
        Ok(())
    }

    /// 規則 SplitComponents（変数を共有しない選言による場合分け）:
    /// 節のリテラルを「変数を共有するもの同士」でまとめた成分を C_1, …, C_k（k ≥ 2）とすると、
    /// ∀v̄.(C_1 ∨ … ∨ C_k) ⇔ (∀.C_1) ∨ … ∨ (∀.C_k)（成分は変数を共有しないので量化子を分配できる）。
    /// よって枝を k 個の子に分け、子 i では C_i を仮定する。各点ごとの選言（同じ変数を共有する
    /// 「f(x)=x ∨ f(x)=0」など）はひとつの成分になるので、この規則では分けられない。
    pub fn split_components(&mut self, b: BranchId, fact: Fact) -> R<Vec<(BranchId, Fact)>> {
        self.check_splittable(b)?;
        let c = self.premise(fact, b)?.clone();
        let comps = components(&c);
        if comps.len() < 2 {
            return Err("変数を共有しない成分が2つ以上ない".into());
        }
        self.branches[b.0 as usize].split = Some(Split::Components { fact });
        let mut out = Vec::new();
        for (i, comp) in comps.into_iter().enumerate() {
            let child = self.new_child(b);
            let cl = Clause::new(c.nvars(), comp)?;
            let h = self.push(cl, child, Rule::Hypothesis { parent: b, child_index: i });
            self.branches[child.0 as usize].hyps.push(h);
            out.push((child, h));
        }
        Ok(out)
    }

    /// 規則 SplitExcludedMiddle（排中律による場合分け）:
    /// 任意の節 C について (∀v̄. C(v̄)) ∨ (∃ā. ¬C(ā))。
    /// 子0 では C を仮定し、子1 では新しい定数 ā（変数ごとに1つ。検証核が番号を割り当て、
    /// 子1とその子孫でのみ有効）を導入して、C の各リテラル L について ¬L(ā) を仮定する。
    pub fn split_em(&mut self, b: BranchId, clause: Clause) -> R<(BranchId, Fact, BranchId, Vec<Fact>, Vec<u32>)> {
        self.check_splittable(b)?;
        self.check_clause_terms(&clause, b)?;
        if clause.is_false() || clause.is_tautology() {
            return Err("自明な節では場合分けしない".into());
        }
        let c0 = self.new_child(b);
        let c1 = self.new_child(b);
        let mut consts = Vec::new();
        let mut s = Vec::new();
        for _ in 0..clause.nvars() {
            let id = self.consts.len() as u32;
            self.consts.push(ConstRec { branch: c1 });
            consts.push(id);
            s.push(Poly::cnst(id));
        }
        self.branches[b.0 as usize].split = Some(Split::ExcludedMiddle { clause: clause.clone(), consts: consts.clone() });
        let h0 = self.push(clause.clone(), c0, Rule::Hypothesis { parent: b, child_index: 0 });
        self.branches[c0.0 as usize].hyps.push(h0);
        let mut hs = Vec::new();
        for l in clause.lits() {
            let nl = l.negate().subst_vars(&s);
            let cl = Clause::new(0, vec![nl])?;
            let h = self.push(cl, c1, Rule::Hypothesis { parent: b, child_index: 1 });
            self.branches[c1.0 as usize].hyps.push(h);
            hs.push(h);
        }
        Ok((c0, h0, c1, hs, consts))
    }

    /// 規則 Merge（場合の合流）:
    /// 枝 b の各子 c_i について、c_i が閉じている（矛盾）か、c_i で成り立つ事実の節がすべて同じ C なら、
    /// C は b で成り立つ。C は b で有効な定数だけを含まなければならない（子で導入した定数は不可）。
    /// 根拠: 場合分けは網羅的なので、b の任意の状況でどれかの子の仮定が成り立つ。
    pub fn merge(&mut self, b: BranchId, facts: Vec<Option<Fact>>) -> R<Fact> {
        self.check_branch(b)?;
        let children = self.branches[b.0 as usize].children.clone();
        if children.is_empty() || children.len() != facts.len() {
            return Err("子の数と事実の数が一致しない".into());
        }
        let mut clause: Option<Clause> = None;
        for (c, f) in children.iter().zip(&facts) {
            match f {
                None => {
                    if !self.is_closed(*c) {
                        return Err("事実のない子が閉じていない".into());
                    }
                }
                Some(f) => {
                    let cl = self.premise(*f, *c)?.clone();
                    match &clause {
                        None => clause = Some(cl),
                        Some(prev) => {
                            if *prev != cl {
                                return Err("子ごとの事実が一致しない".into());
                            }
                        }
                    }
                }
            }
        }
        let clause = clause.ok_or("すべての子が閉じている（矛盾は自動的に親へ伝わる）")?;
        self.check_clause_terms(&clause, b)?;
        self.branches[b.0 as usize].merged = true;
        Ok(self.push(clause, b, Rule::Merge { parent: b, facts }))
    }

    /// 操作 AbandonSplit（場合分けの取り消し）:
    /// 枝 b の場合分けをなかったことにし、b を再び葉に戻す。子孫の枝はすべて無効になり、
    /// その事実・定数は以後どこでも使えない（無効な枝を対象にした規則の呼び出しはすべて拒否される）。
    /// 根拠: 子孫の枝の事実はもともと子孫の枝でしか使えない（前提の祖先検査・定数のスコープ検査）ので、
    /// それらを捨てても b とその祖先で成り立つ事実には影響しない。ただし Merge で子から b へ持ち上げた
    /// 事実がある場合は、その根拠を残すため取り消せない。
    pub fn abandon_split(&mut self, b: BranchId) -> R<()> {
        self.check_branch(b)?;
        if self.branches[b.0 as usize].merged {
            return Err("Merge で事実を持ち上げた場合分けは取り消せない".into());
        }
        let children = std::mem::take(&mut self.branches[b.0 as usize].children);
        if children.is_empty() {
            return Err("場合分けされていない".into());
        }
        let mut stack = children;
        while let Some(c) = stack.pop() {
            let r = &mut self.branches[c.0 as usize];
            r.dead = true;
            stack.extend(r.children.iter().copied());
        }
        self.branches[b.0 as usize].split = None;
        Ok(())
    }

    // ------------------------------------------------------------------
    // 解の検証と結論

    /// 関数族 x ↦ g(x; p̄) が方程式の解であることを厳密な記号計算で確かめる。
    /// g は Var(0) と、変数を含まない原子（パラメータ）だけを最上位に含む多項式でなければならない。
    /// 各パラメータを独立な記号に置き換え、f(t) := g(t) を方程式の両辺に（内側から）代入して、
    /// 差が x, y, パラメータの多項式として恒等的に 0 になることを確認する。
    pub fn verify_solution(&self, g: &Poly) -> R<Family> {
        let mut params: Vec<Atom> = Vec::new();
        for (m, _) in g.terms() {
            for (a, _) in m.factors() {
                match a {
                    Atom::Var(0) => {}
                    Atom::Var(_) => return Err("解の式に x 以外の変数がある".into()),
                    other => {
                        if other.has_var() {
                            return Err("解の式の原子が x を含む（f(x) などは不可）".into());
                        }
                        if !params.contains(other) {
                            params.push(other.clone());
                        }
                    }
                }
            }
        }
        params.sort();
        let template = map_top_atoms(g, &mut |a| match a {
            Atom::Var(0) => Poly::var(0),
            other => {
                let k = params.iter().position(|p| p == other).unwrap() as u32;
                Poly::var(2 + k)
            }
        });
        let np = params.len() as u32;
        let apply = |t: &Poly| -> Poly {
            t.transform(&mut |a| match a {
                Atom::F(arg) => {
                    let mut s = vec![(*arg).clone(), Poly::var(1)];
                    for k in 0..np {
                        s.push(Poly::var(2 + k));
                    }
                    template.subst_vars(&s)
                }
                other => Poly::from_atom(other),
            })
        };
        let lhs = apply(&self.lhs);
        let rhs = apply(&self.rhs);
        if !lhs.sub(&rhs).is_zero() {
            return Err("方程式を恒等的には満たさない".into());
        }
        Ok(Family { kernel: self.id, g: g.clone(), template, params })
    }

    /// 葉 b で「∀x. f(x) = g(x)」が成り立ち、g が検証済みの解の族なら、その葉を「解が確定」とする。
    pub fn mark_solution(&mut self, b: BranchId, fact: Fact, fam: Family) -> R<()> {
        self.check_branch(b)?;
        if fam.kernel != self.id {
            return Err("別の検証核で検証された族".into());
        }
        let r = &self.branches[b.0 as usize];
        if !r.children.is_empty() || r.is_settled() {
            return Err("葉ではないか既に解が確定している".into());
        }
        let c = self.premise(fact, b)?;
        let want = Clause::new(1, vec![Lit::eq(Poly::f(Poly::var(0)).sub(&fam.g))])?;
        if *c != want {
            return Err("事実が ∀x. f(x) = g(x) の形ではない".into());
        }
        self.branches[b.0 as usize].solution = Some((fact, fam));
        Ok(())
    }

    /// Root-only terminal certificate. No candidate supplied by the caller;
    /// a full identity match proves the classification in both directions.
    /// Ordinary polynomial members also pass the independent substitution
    /// checker. Mirror also verifies its absolute-value branch independently.
    pub fn classify_range(&mut self)->R<&'static str>{
        use crate::RangeForm::*;
        let form=crate::range::classify(&self.lhs,&self.rhs)
            .ok_or("像の分類定理の前提外")?;
        let x=Poly::var(0);
        let zero=Poly::zero();
        let polys=match &form {
            Fibers{free:true,b,d,..}=>vec![zero.clone(),x.scale(&(d/b)).add(&Poly::f(zero))],
            ShiftPolar{roots,..}|Mirror{roots,..}|Fibers{roots,..}=>roots.iter().map(|m|x.scale(m)).collect(),
            RayDifference{m,..}=>vec![zero,x.scale(m)],
            Polarized{roots,..}|ImagePencil{roots,..}|ImageGroup{roots,..}=>roots.iter().map(|(m,h)|x.scale(m).add(&Poly::constant(h.clone()))).collect(),
            GraphPair{roots,u,h:d,..}|Reciprocal{roots,u,d,..}=>roots.iter().map(|m|x.sub(&Poly::constant(u.clone())).scale(m).sub(&Poly::constant(d.clone()))).collect(),
            PowerShift{slopes:None,..}|RayQuotient{slopes:None,..}=>vec![x.mul(&Poly::f(zero))],
            PowerShift{slopes:Some(roots),..}|RayQuotient{slopes:Some(roots),..}|
            SquareCommute{roots,..}|ImagePivot{roots,..}|EvenShift{roots,..}|SquareShift{roots,..}|SlicePair{roots,..}|Character{roots,..}=>roots.iter().map(|t|x.scale(t)).collect(),
            Orbit{a,b,c,d,..}=>if b*c*c==a*a*d {vec![zero,x.scale(&(c/a))]}else{vec![zero]},
            UpperRay{scale,..}=>vec![x.scale(scale)],
            Multiplier{a,b}=>vec![zero.clone(),x.scale(&(b/a)).add(&Poly::f(zero))],
            Idempotent{a}=>vec![zero,x.scale(&a.recip())],
        };
        let families=polys.iter().map(|g|self.verify_solution(g)).collect::<R<Vec<_>>>()?;
        let name=form.name();
        let mut piecewise=vec![];
        if let PowerShift{point:Some(c),..}=&form {
            piecewise.push(self.verify_piecewise(vec![crate::poly::q(0)],vec![Poly::zero(),Poly::constant(c.clone()),Poly::zero()])?);
        }
        if let Mirror{abs:Some(m),..}=&form {
            let line=x.scale(m);
            piecewise.push(self.verify_piecewise(vec![crate::poly::q(0)],vec![line.neg(),Poly::zero(),line])?);
        }
        self.range=Some((form,families,piecewise));
        Ok(name)
    }
    pub fn range_form(&self)->Option<&crate::RangeForm>{self.range.as_ref().map(|v|&v.0)}

    /// 証明木全体の結論。すべての葉が閉じているか解の形が確定していれば complete。
    pub fn conclude(&self) -> Conclusion {
        if let Some((_,families,piecewise))=&self.range {
            return Conclusion{complete:true, families:families.clone(), pw_families:piecewise.clone(),
                add_families:vec![],open_leaves:vec![],range_form:self.range_form().cloned()};
        }
        let mut families: Vec<Family> = Vec::new();
        let mut pw: Vec<PwFamily> = Vec::new();
        let mut add: Vec<AddFamily> = Vec::new();
        let mut open = Vec::new();
        self.collect(ROOT, &mut families, &mut pw, &mut add, &mut open);
        Conclusion { range_form:None, complete: open.is_empty(), families, pw_families: pw, add_families: add, open_leaves: open }
    }

    fn collect(&self, b: BranchId, fams: &mut Vec<Family>, pw: &mut Vec<PwFamily>, add: &mut Vec<AddFamily>, open: &mut Vec<BranchId>) {
        if self.is_closed(b) {
            return;
        }
        let r = &self.branches[b.0 as usize];
        if r.children.is_empty() {
            if let Some((_, fam)) = &r.solution {
                if !fams.iter().any(|f| f.template == fam.template) {
                    fams.push(fam.clone());
                }
            } else if let Some((_, fam)) = &r.pw_solution {
                if !pw.iter().any(|f| f.breaks == fam.breaks && f.pieces == fam.pieces) {
                    pw.push(fam.clone());
                }
            } else if let Some((_, fam)) = &r.add_solution {
                if !add.iter().any(|f| f.template == fam.template) {
                    add.push(fam.clone());
                }
            } else {
                open.push(b);
            }
            return;
        }
        for &c in &r.children {
            self.collect(c, fams, pw, add, open);
        }
    }

    /// 加法的関数を含む族 x ↦ A(x) + g(x; p̄)（A は任意の加法的関数）が方程式の解であることを、
    /// 厳密な記号計算で確かめる。g の条件は verify_solution と同じ（Var(0) とパラメータの多項式）。
    ///
    /// 方法: 方程式の両辺で f(t) を内側から A(t) + g(t) に置き換える。A(t) は、t を有理数係数の単項式の和
    /// t = Σ q_i·m_i に展開して Σ q_i·A(m_i) とし、異なる単項式 m_i の A(m_i) を互いに独立な記号として扱う。
    /// 差が x, y, パラメータ, A(m_i) の多項式として恒等的に 0 になることを確認する。
    ///
    /// 根拠: 加法的関数は有理数倍を保つ（A(n·s) = n·A(s) を帰納法で示し、A(s) = n·A(s/n) から A(s/n) = A(s)/n、
    /// A(0) = 0, A(−s) = −A(s)）。よって係数 q_i が有理数なら A(Σ q_i·m_i) = Σ q_i·A(m_i) は任意の実数値の m_i で
    /// 成り立つ（m_i が実数のパラメータを含んでもよい。A(p) を p·A(1) とはしない）。展開後の差が記号の多項式として
    /// 恒等的に 0 なら、記号にどんな実数を入れても 0 なので、どの加法的関数 A・どのパラメータの値でも方程式が成り立つ。
    /// （恒等的に 0 にならないときは何も結論しない。）
    pub fn verify_additive(&self, g: &Poly) -> R<AddFamily> {
        self.verify_additive_kind(g, AddKind::Free)
    }

    /// verify_additive の、条件つきの加法的関数版（kind が Free 以外なら g = 0 に限る）。
    /// 展開で A(m) の m がちょうど A(u) のとき（係数 1 の単独の原子）、Involution なら A(A(u)) を u、
    /// Projection なら A(u) に置き換える。根拠: 条件を満たす A では任意の実数 u で A(A(u)) = u（または A(u)）。
    pub fn verify_additive_kind(&self, g: &Poly, kind: AddKind) -> R<AddFamily> {
        if kind != AddKind::Free && !g.is_zero() {
            return Err("条件つきの加法的な族は g = 0 に限る".into());
        }
        let mut params: Vec<Atom> = Vec::new();
        for (m, _) in g.terms() {
            for (a, _) in m.factors() {
                match a {
                    Atom::Var(0) => {}
                    Atom::Var(_) => return Err("族の式に x 以外の変数がある".into()),
                    other => {
                        if other.has_var() {
                            return Err("族の式の原子が x を含む（f(x) などは不可）".into());
                        }
                        if !params.contains(other) {
                            params.push(other.clone());
                        }
                    }
                }
            }
        }
        params.sort();
        let template = map_top_atoms(g, &mut |a| match a {
            Atom::Var(0) => Poly::var(0),
            other => {
                let k = params.iter().position(|p| p == other).unwrap() as u32;
                Poly::var(2 + k)
            }
        });
        let np = params.len() as u32;
        // 展開後の A(m) は原子 F(m) で表す（元の f とは別の記号。展開の結果に元の f は残らない）
        let apply = |t: &Poly| -> Poly {
            t.transform(&mut |a| match a {
                Atom::F(arg) => {
                    let mut out = Poly::zero();
                    for (m, c) in arg.terms() {
                        // m が A(u)（係数 1・指数 1 の単独の原子）なら条件で書き換える
                        let inner = match m.factors() {
                            [(Atom::F(u), 1)] => Some((**u).clone()),
                            _ => None,
                        };
                        let term = match (kind, inner) {
                            (AddKind::Involution, Some(u)) => u,
                            (AddKind::Projection, Some(u)) => Poly::f(u),
                            _ => Poly::f(Poly::mono(m.clone(), Q::one())),
                        };
                        out = out.add(&term.scale(c));
                    }
                    let mut s = vec![(*arg).clone(), Poly::var(1)];
                    for k in 0..np {
                        s.push(Poly::var(2 + k));
                    }
                    out.add(&template.subst_vars(&s))
                }
                other => Poly::from_atom(other),
            })
        };
        if self.lhs.has_inv() || self.rhs.has_inv() {
            return Err("逆数を含む方程式は扱わない".into());
        }
        let (lhs, rhs) = if let AddKind::RankOne { a, b, c } = kind {
            if b == 0 { return Err("有理数値の項が消えている".into()); }
            (expand_rank_one(&self.lhs, a, b, c), expand_rank_one(&self.rhs, a, b, c))
        } else {
            (apply(&self.lhs), apply(&self.rhs))
        };
        if !lhs.sub(&rhs).is_zero() {
            return Err("任意の加法的関数については方程式を恒等的には満たさない".into());
        }
        Ok(AddFamily { kernel: self.id, g: g.clone(), template, params, kind })
    }

    /// 葉 b で「∀x,y. f(x+y) − f(x) − f(y) − (g(x+y) − g(x) − g(y)) = 0」が成り立ち、x ↦ A(x) + g(x) が
    /// 検証済みの加法的な族なら、その葉を「解が確定（加法的な族）」とする。
    /// 根拠: h(x) = f(x) − g(x) とおくと事実は h(x+y) = h(x) + h(y)、つまり h は加法的なので f = h + g は族に属する
    /// （g のパラメータ f(0) などは、この f での値をとる）。この葉の解は族に含まれ、族はすべて解である。
    pub fn mark_additive(&mut self, b: BranchId, fact: Fact, fam: AddFamily) -> R<()> {
        if fam.kind != AddKind::Free {
            return Err("条件つきの族は mark_additive_constrained を使う".into());
        }
        self.mark_additive_inner(b, fact, None, fam)
    }

    /// 条件つきの加法的な族（g = 0）での確定: 葉 b に加法性「∀x,y. f(x+y) − f(x) − f(y) = 0」と
    /// 条件「∀x. f(f(x)) − x = 0」（Involution）または「∀x. f(f(x)) − f(x) = 0」（Projection）があれば、
    /// f は条件を満たす加法的関数なので族に属する。
    pub fn mark_additive_constrained(&mut self, b: BranchId, fact: Fact, constraint: Fact, fam: AddFamily) -> R<()> {
        let x = Poly::var(0);
        let ffx = Poly::f(Poly::f(x.clone()));
        let want = match fam.kind {
            AddKind::RankOne { .. } => return Err("有理数値の族は存在証明専用".into()),
            AddKind::Free => return Err("条件のない族は mark_additive を使う".into()),
            AddKind::Involution => Clause::new(1, vec![Lit::eq(ffx.sub(&x))])?,
            AddKind::Projection => Clause::new(1, vec![Lit::eq(ffx.sub(&Poly::f(x)))])?,
        };
        if *self.premise(constraint, b)? != want {
            return Err("条件の事実の形が違う".into());
        }
        self.mark_additive_inner(b, fact, Some(constraint), fam)
    }

    fn mark_additive_inner(&mut self, b: BranchId, fact: Fact, constraint: Option<Fact>, fam: AddFamily) -> R<()> {
        self.check_branch(b)?;
        if fam.kernel != self.id {
            return Err("別の検証核で検証された族".into());
        }
        let r = &self.branches[b.0 as usize];
        if !r.children.is_empty() || r.is_settled() {
            return Err("葉ではないか既に解が確定している".into());
        }
        let c = self.premise(fact, b)?;
        let x = Poly::var(0);
        let y = Poly::var(1);
        let gxy = fam.g.subst_vars(&[x.add(&y)]);
        let gx = fam.g.subst_vars(&[x.clone()]);
        let gy = fam.g.subst_vars(&[y.clone()]);
        let core = Poly::f(x.add(&y)).sub(&Poly::f(x)).sub(&Poly::f(y));
        let want = Clause::new(2, vec![Lit::eq(core.sub(&gxy.sub(&gx).sub(&gy)))])?;
        if *c != want {
            return Err("事実が ∀x,y. f(x+y) − f(x) − f(y) = g(x+y) − g(x) − g(y) の形ではない".into());
        }
        let mut facts = vec![fact];
        facts.extend(constraint);
        self.branches[b.0 as usize].add_solution = Some((facts, fam));
        Ok(())
    }

    /// 区分的な族が解であることを確かめる（詳細は piecewise モジュール）
    pub fn verify_piecewise(&self, breaks: Vec<Q>, pieces: Vec<Poly>) -> R<PwFamily> {
        crate::piecewise::verify(&self.lhs, &self.rhs, &breaks, &pieces)?;
        Ok(PwFamily { kernel: self.id, breaks, pieces })
    }

    /// 対数基底上の任意の選択（LogMap、全域専用）または
    /// 任意の区間をもつ族（ある開区間で f が任意の値・0 以上 / 以下の任意の値・各点で 2 つの式の一方）が、
    /// その区間でどの値を選んでも解であることを確かめる（詳細は piecewise モジュール）。病的な解の存在の証明に使う。
    pub fn verify_arbitrary(&self, breaks: Vec<Q>, pieces: Vec<crate::piecewise::ArbPiece>) -> R<crate::piecewise::ArbFamily> {
        crate::piecewise::verify_arbitrary(&self.lhs, &self.rhs, &breaks, &pieces)?;
        Ok(crate::piecewise::ArbFamily { kernel: self.id, breaks, pieces })
    }

    /// 有理数と無理数で式を変える族 f(x) = g₁(x)（x が有理数）、g₂(x)（x が無理数）が解であることを確かめる
    /// （詳細は rational モジュール）。g₁ ≠ g₂ なので、病的な解（多項式や区分的な式で書けない解）の存在の証明に使う。
    pub fn verify_rational_split(&self, g_rat: Poly, g_irr: Poly) -> R<crate::rational::QsFamily> {
        crate::rational::verify(false,&self.lhs, &self.rhs, &g_rat, &g_irr)?;
        Ok(crate::rational::QsFamily { kernel: self.id, algebraic:false, g_rat, g_irr })
    }

    /// The real algebraic numbers form a countable dense subfield. Its
    /// complement is dense too. Distinct polynomials differ off finitely
    /// many points, so this gives a pathological witness, not a closed leaf.
    pub fn verify_algebraic_split(&self, g_rat:Poly, g_irr:Poly) -> R<crate::rational::QsFamily> {
        crate::rational::verify(true,&self.lhs,&self.rhs,&g_rat,&g_irr)?;
        Ok(crate::rational::QsFamily { kernel:self.id, algebraic:true, g_rat, g_irr })
    }

    /// 葉 b で、区分的な族の各区間 i について事実 facts[i] が「その区間では f(x) = g_i(x)」を与えるなら、
    /// 葉を「解が確定」とする。facts[i] の節は、f を含む等式リテラル λ(f(t) − h) = 0（t = x、または点の区間では
    /// t = 区切り点）がちょうど 1 つで、他のリテラルは x の 1 次式でその区間全体で偽、h は区間上で g_i と一致すること。
    /// 根拠: 区間上では他のリテラルが偽なので f(x) = h(x) = g_i(x)。区間は実数全体を覆う。
    pub fn mark_piecewise(&mut self, b: BranchId, facts: Vec<Fact>, fam: PwFamily) -> R<()> {
        self.check_branch(b)?;
        if fam.kernel != self.id {
            return Err("別の検証核で検証された族".into());
        }
        let r = &self.branches[b.0 as usize];
        if !r.children.is_empty() || r.is_settled() {
            return Err("葉ではないか既に解が確定している".into());
        }
        if facts.len() != fam.pieces.len() {
            return Err("区間の数と事実の数が合わない".into());
        }
        for (i, f) in facts.iter().enumerate() {
            let c = self.premise(*f, b)?.clone();
            let (lo, hi) = fam.interval(i);
            let point = i % 2 == 1;
            // The value at this point is a free parameter, not a
            // constraint. Choose it to be f(0) for this branch. The
            // converse has already been verified for EVERY parameter.
            if point && fam.free_origin() { continue; }
            if c.nvars() > 1 {
                return Err("事実の変数が多すぎる".into());
            }
            let mut found = false;
            for l in c.lits() {
                if l.poly().has_f() {
                    if found || l.rel() != Rel::Eq {
                        return Err("f を含むリテラルは等式 1 つだけ".into());
                    }
                    found = true;
                    // λ(f(t) − h) の形
                    let t = if c.nvars() == 1 {
                        Poly::var(0)
                    } else if point {
                        Poly::constant(lo.clone().unwrap())
                    } else {
                        return Err("閉じた事実は点の区間にだけ使える".into());
                    };
                    let fa = Atom::F(std::rc::Rc::new(t.clone()));
                    let p = l.poly();
                    let lam = p
                        .terms()
                        .iter()
                        .find(|(m, _)| m.factors().len() == 1 && m.factors()[0] == (fa.clone(), 1))
                        .map(|(_, c)| c.clone())
                        .ok_or("f(x) の項がない")?;
                    let h = Poly::from_atom(fa).sub(&p.scale(&(Q::one() / lam)));
                    if h.has_f() || h.has_inv() || !h.consts().is_empty() || h.vars().iter().any(|&v| v != 0) {
                        return Err("h が x の多項式ではない".into());
                    }
                    let g = &fam.pieces[i];
                    let agree = if point {
                        let bp = Poly::constant(lo.clone().unwrap());
                        h.subst_vars(&[bp.clone()]) == g.subst_vars(&[bp])
                    } else {
                        h == *g
                    };
                    if !agree {
                        return Err("区間上で式が一致しない".into());
                    }
                } else if !crate::piecewise::literal_false_on(l.poly(), l.rel(), &lo, &hi, point) {
                    return Err("条件リテラルが区間全体で偽になっていない".into());
                }
            }
            if !found {
                return Err("f(x) = h(x) のリテラルがない".into());
            }
        }
        self.branches[b.0 as usize].pw_solution = Some((facts, fam));
        Ok(())
    }
}

/// 最上位の原子だけを置き換える（引数の中には入らない）
fn map_top_atoms(p: &Poly, g: &mut dyn FnMut(&Atom) -> Poly) -> Poly {
    let mut out = Poly::zero();
    for (m, c) in p.terms() {
        let mut prod = Poly::constant(c.clone());
        for (a, e) in m.factors() {
            prod = prod.mul(&g(a).pow(*e));
        }
        out = out.add(&prod);
    }
    out
}

/// 節のリテラルを、変数を共有するもの同士で連結成分に分ける（変数を含まないリテラルはそれぞれ単独の成分）
pub fn components(c: &Clause) -> Vec<Vec<Lit>> {
    let lits = c.lits();
    let n = lits.len();
    let vars: Vec<BTreeSet<u32>> = lits.iter().map(|l| l.poly().vars()).collect();
    let mut comp: Vec<usize> = (0..n).collect();
    fn find(c: &mut Vec<usize>, i: usize) -> usize {
        let mut i = i;
        while c[i] != i {
            c[i] = c[c[i]];
            i = c[i];
        }
        i
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if !vars[i].is_disjoint(&vars[j]) {
                let (a, b) = (find(&mut comp, i), find(&mut comp, j));
                comp[a] = b;
            }
        }
    }
    let mut groups: Vec<(usize, Vec<Lit>)> = Vec::new();
    for i in 0..n {
        let r = find(&mut comp, i);
        match groups.iter_mut().find(|(k, _)| *k == r) {
            Some((_, v)) => v.push(lits[i].clone()),
            None => groups.push((r, vec![lits[i].clone()])),
        }
    }
    groups.into_iter().map(|(_, v)| v).collect()
}
