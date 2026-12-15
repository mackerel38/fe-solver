//! 検証核の推論規則ごとのテスト。各規則について、正しい使い方で期待どおりの節が出ること、
//! 誤った使い方（前提の形が違う・スコープ外の定数・別の枝の事実など）が拒否されることを確かめる。

use fe_kernel::poly::{q, qf};
use fe_kernel::{Clause, Fact, Kernel, Lit, Poly, Rel, Q, ROOT};

fn x() -> Poly {
    Poly::var(0)
}
fn y() -> Poly {
    Poly::var(1)
}
fn f(p: Poly) -> Poly {
    Poly::f(p)
}
fn c(n: i64) -> Poly {
    Poly::int(n)
}
fn cl(nvars: u32, lits: Vec<Lit>) -> Clause {
    Clause::new(nvars, lits).unwrap()
}

/// f(x + f(y)) = x + y
fn k_fxfy() -> Kernel {
    Kernel::new(f(x().add(&f(y()))), x().add(&y())).unwrap()
}
/// f(x + y) = x + y
fn k_simple() -> Kernel {
    Kernel::new(f(x().add(&y())), x().add(&y())).unwrap()
}

#[test]
fn axiom_is_the_equation() {
    let k = k_fxfy();
    let a = k.axiom();
    assert_eq!(*k.clause(a), cl(2, vec![Lit::eq(f(x().add(&f(y()))).sub(&x()).sub(&y()))]));
}

#[test]
fn kernel_rejects_equation_with_constants_or_extra_vars() {
    assert!(Kernel::new(f(Poly::var(2)), x()).is_err());
    assert!(Kernel::new(f(Poly::cnst(0)), x()).is_err());
    assert!(Kernel::new(Poly::inv(x()), x()).is_err());
}

#[test]
fn instantiate_ok_and_errors() {
    let mut k = k_fxfy();
    let a = k.axiom();
    // P(0, y): f(f(y)) = y   （新しい節の変数は y を Var(0) として 1 個）
    let p = k.instantiate(ROOT, a, vec![c(0), x()], 1).unwrap();
    assert_eq!(*k.clause(p), cl(1, vec![Lit::eq(f(f(x())).sub(&x()))]));
    // 代入の個数が違う
    assert!(k.instantiate(ROOT, a, vec![c(0)], 1).is_err());
    // 範囲外の変数
    assert!(k.instantiate(ROOT, a, vec![c(0), y()], 1).is_err());
    // 存在しない定数
    assert!(k.instantiate(ROOT, a, vec![Poly::cnst(0), x()], 1).is_err());
    // f を含む式を代入してよい: P(x - f(y), y): f(x) = x - f(y) + y
    let p2 = k.instantiate(ROOT, a, vec![x().sub(&f(y())), y()], 2).unwrap();
    assert_eq!(*k.clause(p2), cl(2, vec![Lit::eq(f(x()).sub(&x()).add(&f(y())).sub(&y()))]));
}

#[test]
fn lincomb_ok_and_errors() {
    let mut k = k_fxfy();
    let a = k.axiom();
    let p1 = k.instantiate(ROOT, a, vec![x().sub(&f(y())), y()], 2).unwrap(); // f(x) - x + f(y) - y = 0
    let p2 = k.instantiate(ROOT, p1, vec![x(), c(0)], 1).unwrap(); // f(x) - x + f(0) = 0
    // p1(x,y) - p2(x) = f(y) - y - f(0)
    let r = k.lincomb(ROOT, 2, vec![(c(1), p1, 0), (c(-1), p2, 0)]).unwrap();
    assert_eq!(*k.clause(r), cl(2, vec![Lit::eq(f(y()).sub(&y()).sub(&f(c(0))))]));
    // 多項式係数
    let r2 = k.lincomb(ROOT, 1, vec![(x(), p2, 0)]).unwrap();
    assert_eq!(*k.clause(r2), cl(1, vec![Lit::eq(x().mul(&f(x())).sub(&x().pow(2)).add(&x().mul(&f(c(0)))))]));
    // 前提の変数が多すぎる
    assert!(k.lincomb(ROOT, 1, vec![(c(1), p1, 0)]).is_err());
    // 不等式リテラルには使えない
    let sq = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(0), false).unwrap();
    assert!(k.lincomb(ROOT, 1, vec![(c(1), sq, 0)]).is_err());
    // 側リテラルが引き継がれる
    let t = k.trichotomy(ROOT, 1, x()).unwrap(); // x>0 | x=0 | -x>0
    let eq_idx = k.clause(t).lits().iter().position(|l| l.rel() == Rel::Eq).unwrap();
    let r3 = k.lincomb(ROOT, 1, vec![(c(2), t, eq_idx)]).unwrap();
    assert_eq!(k.clause(r3).lits().len(), 3);
}

#[test]
fn congruence_ok_and_errors() {
    let mut k = k_fxfy();
    let a = k.axiom();
    let ffy = k.instantiate(ROOT, a, vec![c(0), x()], 1).unwrap(); // f(f(x)) - x = 0
    // f(u + 1·(f(f(x)) - x)) = f(u) で u = x: f(f(f(x))) = f(x)
    let r = k.congruence(ROOT, 1, x(), vec![(c(1), ffy, 0)]).unwrap();
    assert_eq!(*k.clause(r), cl(1, vec![Lit::eq(f(f(f(x()))).sub(&f(x())))]));
    // 乗数つき・複数前提: f(y + 2(f(f(y)) - y)) と f(y) が等しい
    let ffy2 = k.instantiate(ROOT, a, vec![c(0), y()], 2).unwrap();
    let r2 = k.congruence(ROOT, 2, y(), vec![(c(2), ffy2, 0), (c(1), ffy, 0)]).unwrap();
    let arg = y().add(&f(f(y())).sub(&y()).scale(&q(2))).add(&f(f(x())).sub(&x()));
    assert_eq!(*k.clause(r2), cl(2, vec![Lit::eq(f(arg).sub(&f(y())))]));
    let sq = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(0), false).unwrap();
    assert!(k.congruence(ROOT, 1, x(), vec![(c(1), sq, 0)]).is_err());
    // 範囲外の変数を base に使えない
    assert!(k.congruence(ROOT, 1, y(), vec![(c(1), ffy, 0)]).is_err());
    // 前提の変数が多すぎる
    assert!(k.congruence(ROOT, 1, x(), vec![(c(1), ffy2, 0)]).is_err());
    assert!(k.congruence(ROOT, 1, x(), vec![]).is_err());
}

#[test]
fn eq_or_ne_rule() {
    let mut k = k_simple();
    let e = k.eq_or_ne(ROOT, 1, x().sub(&c(2))).unwrap();
    assert_eq!(*k.clause(e), cl(1, vec![Lit::eq(x().sub(&c(2))), Lit::ne(x().sub(&c(2)))]));
    assert!(k.eq_or_ne(ROOT, 1, y()).is_err());
    // 条件付き代入の例: x = 0 ∨ f(x) = x と f(0) = 0 から f(x) = x
    let k2 = Kernel::new(f(x().mul(&y())), x().mul(&f(y()))).unwrap();
    let mut k2 = k2;
    let a = k2.axiom();
    let p1 = k2.instantiate(ROOT, a, vec![x(), c(1)], 1).unwrap(); // f(x) = x f(1)
    let p0 = k2.instantiate(ROOT, a, vec![c(0), c(0)], 0).unwrap(); // f(0) = 0
    let em = k2.eq_or_ne(ROOT, 1, x()).unwrap(); // x = 0 ∨ x ≠ 0
    let ei = k2.clause(em).lits().iter().position(|l| l.rel() == Rel::Eq).unwrap();
    // x = 0 なら f(x) = f(0): congruence(base 0, 1·x)
    let cg = k2.congruence(ROOT, 1, c(0), vec![(c(1), em, ei)]).unwrap(); // f(x) - f(0) = 0 ∨ x ≠ 0
    let ci = k2.clause(cg).lits().iter().position(|l| l.rel() == Rel::Eq).unwrap();
    let lc = k2.lincomb(ROOT, 1, vec![(c(1), cg, ci), (c(1), p0, 0)]).unwrap(); // f(x) = 0 ∨ x ≠ 0
    assert_eq!(*k2.clause(lc), cl(1, vec![Lit::eq(f(x())), Lit::ne(x())]));
    let _ = p1;
}

#[test]
fn zero_product_and_nonzero_factor() {
    let mut k = k_simple();
    let a = k.axiom();
    let p = k.instantiate(ROOT, a, vec![x(), c(0)], 1).unwrap(); // f(x) - x = 0
    let m = k.lincomb(ROOT, 1, vec![(x(), p, 0)]).unwrap(); // x f(x) - x^2 = 0
    let z = k.zero_product(ROOT, m, 0, vec![x(), f(x()).sub(&x())]).unwrap();
    assert_eq!(*k.clause(z), cl(1, vec![Lit::eq(x()), Lit::eq(f(x()).sub(&x()))]));
    // 定数倍のずれは許す
    assert!(k.zero_product(ROOT, m, 0, vec![x().scale(&q(2)), f(x()).sub(&x())]).is_ok());
    // 積が一致しない
    assert!(k.zero_product(ROOT, m, 0, vec![x(), f(x())]).is_err());
    // ≠ には使えない / NonzeroFactor は ≠ のみ
    let t = k.trichotomy(ROOT, 1, x().mul(&y().add(&c(1)))).unwrap_err();
    assert!(t.contains("範囲外"));
    let (_, _, c1, hs, _) = k.split_em(ROOT, cl(1, vec![Lit::eq(x().mul(&f(x())))])).unwrap();
    // 子1: a·f(a) ≠ 0
    let h = hs[0];
    let a0 = Poly::cnst(0);
    let nf = k.nonzero_factor(c1, h, 0, vec![a0.clone(), f(a0.clone())], 1).unwrap();
    assert_eq!(*k.clause(nf), cl(0, vec![Lit::ne(f(a0.clone()))]));
    assert!(k.nonzero_factor(c1, h, 0, vec![a0.clone(), a0.clone()], 1).is_err());
    assert!(k.zero_product(c1, h, 0, vec![a0.clone(), f(a0)]).is_err());
}

#[test]
fn resolve_ok_and_errors() {
    let mut k = k_simple();
    let t = k.trichotomy(ROOT, 1, x()).unwrap(); // x > 0 | x = 0 | -x > 0
    let sq = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(0), false).unwrap(); // x^2 >= 0
    // -x > 0 と x >= 0 は否定どうし。x >= 0 はまだないので、x^2 では消せない
    let gt_neg = k.clause(t).lits().iter().position(|l| *l == Lit::gt(x().neg())).unwrap();
    assert!(k.resolve(ROOT, t, gt_neg, sq, 0).is_err());
    // x ≥ 0 を作って解消
    let (c0, h0, _c1, _hs, _) = k.split_em(ROOT, cl(1, vec![Lit::ge(f(x()))])).unwrap();
    let _ = h0;
    let ge = k.pos_comb(c0, 1, vec![(q(1), h0, 0)], vec![], vec![], q(0), false).unwrap(); // f(x) >= 0
    let t2 = k.trichotomy(c0, 1, f(x())).unwrap();
    let li = k.clause(t2).lits().iter().position(|l| *l == Lit::gt(f(x()).neg())).unwrap();
    let r = k.resolve(c0, t2, li, ge, 0).unwrap();
    assert_eq!(*k.clause(r), cl(1, vec![Lit::gt(f(x())), Lit::eq(f(x()))]));
}

#[test]
fn trichotomy_and_strict_ne() {
    let mut k = k_simple();
    let t = k.trichotomy(ROOT, 1, x().sub(&c(1))).unwrap();
    assert_eq!(k.clause(t).lits().len(), 3);
    let gt = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(1), true).unwrap(); // x^2 + 1 > 0
    let ne = k.strict_ne(ROOT, gt, 0).unwrap();
    assert_eq!(*k.clause(ne), cl(1, vec![Lit::ne(x().pow(2).add(&c(1)))]));
    let ge = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(0), false).unwrap();
    assert!(k.strict_ne(ROOT, ge, 0).is_err());
}

#[test]
fn pos_comb_rules() {
    let mut k = k_simple();
    // 平方の和: (x - 1)^2 + 2 > 0
    let r = k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x().sub(&c(1)))], q(2), true).unwrap();
    assert_eq!(*k.clause(r), cl(1, vec![Lit::gt(x().pow(2).sub(&x().scale(&q(2))).add(&c(3)))]));
    // 負の係数は不可
    assert!(k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(-1), x())], q(0), false).is_err());
    assert!(k.pos_comb(ROOT, 1, vec![], vec![], vec![], q(-1), false).is_err());
    // 根拠のない strict は不可
    assert!(k.pos_comb(ROOT, 1, vec![], vec![], vec![(q(1), x())], q(0), true).is_err());
    // 矛盾の検出: -1 ≥ 0 は偽のリテラルなので空節になる（等式で打ち消して定数にする）
    let a = k.axiom();
    let p = k.instantiate(ROOT, a, vec![x(), c(0)], 1).unwrap(); // f(x) - x = 0
    let r2 = k.pos_comb(ROOT, 1, vec![], vec![(c(1), p, 0)], vec![], q(0), false).unwrap();
    assert!(k.clause(r2).lits()[0].rel() == Rel::Ge);
    // 根の枝はまだ閉じていない
    assert!(!k.is_closed(ROOT));
}

#[test]
fn contradiction_closes_branch() {
    let mut k = k_simple();
    let a = k.axiom();
    // 子1: f(0) ≠ 0 を仮定。P(0,0): f(0) = 0 と合わせて矛盾。
    let (c0, _h0, c1, hs, _) = k.split_em(ROOT, cl(0, vec![Lit::eq(f(c(0)))])).unwrap();
    let p00 = k.instantiate(c1, a, vec![c(0), c(0)], 0).unwrap(); // f(0) = 0
    let r = k.resolve(c1, p00, 0, hs[0], 0).unwrap();
    assert!(k.clause(r).is_false());
    assert!(k.is_closed(c1));
    assert!(!k.is_closed(c0));
    assert!(!k.is_closed(ROOT));
}

#[test]
fn mul_ineq_rule() {
    let mut k = k_simple();
    let s1 = k.pos_comb(ROOT, 2, vec![], vec![], vec![(q(1), x())], q(1), true).unwrap(); // x^2+1 > 0
    let s2 = k.pos_comb(ROOT, 2, vec![], vec![], vec![(q(1), y())], q(0), false).unwrap(); // y^2 >= 0
    let m = k.mul_ineq(ROOT, s1, 0, s2, 0).unwrap();
    assert_eq!(*k.clause(m), cl(2, vec![Lit::ge(x().pow(2).add(&c(1)).mul(&y().pow(2)))]));
    let s3 = k.pos_comb(ROOT, 2, vec![], vec![], vec![(q(1), y())], q(1), true).unwrap();
    let m2 = k.mul_ineq(ROOT, s1, 0, s3, 0).unwrap();
    assert_eq!(k.clause(m2).lits()[0].rel(), Rel::Gt);
    let a = k.axiom();
    assert!(k.mul_ineq(ROOT, a, 0, s1, 0).is_err());
}

#[test]
fn square_range_rule() {
    // f(x^2 + y) = x^2 + f(y)
    let mut k = Kernel::new(f(x().pow(2).add(&y())), x().pow(2).add(&f(y()))).unwrap();
    let a = k.axiom();
    let p = k.instantiate(ROOT, a, vec![x(), c(0)], 1).unwrap(); // f(x^2) - x^2 - f(0) = 0
    let pre = cl(1, vec![Lit::eq(f(x()).sub(&x()).sub(&f(c(0))))]);
    let r = k.square_range(ROOT, p, 0, pre).unwrap();
    assert_eq!(
        *k.clause(r),
        cl(1, vec![Lit::eq(f(x()).sub(&x()).sub(&f(c(0)))), Lit::gt(x().neg())])
    );
    // 形が合わない（x が x^2 以外の形でも現れる）
    let q2 = k.instantiate(ROOT, a, vec![x(), x()], 1).unwrap(); // f(x^2 + x) - x^2 - f(x)
    let bad = cl(1, vec![Lit::eq(f(x().add(&x())).sub(&x()).sub(&f(x())))]);
    assert!(k.square_range(ROOT, q2, 0, bad).is_err());
    // 偽の前提形（符号違い）も不可
    let bad2 = cl(1, vec![Lit::eq(f(x()).add(&x()).sub(&f(c(0))))]);
    assert!(k.square_range(ROOT, p, 0, bad2).is_err());
}

#[test]
fn inv_axiom_and_weaken() {
    let mut k = k_simple();
    let i = k.inv_axiom(ROOT, 1, x()).unwrap();
    assert_eq!(*k.clause(i), cl(1, vec![Lit::eq(x()), Lit::eq(x().mul(&Poly::inv(x())).sub(&c(1)))]));
    let a = k.axiom();
    let w = k.weaken(ROOT, a, vec![Lit::eq(x().sub(&c(3)))], 2).unwrap();
    assert_eq!(k.clause(w).lits().len(), 2);
    assert!(k.weaken(ROOT, a, vec![], 1).is_err());
}

#[test]
fn split_components_rejects_pointwise_disjunction() {
    // f(x^2) = f(x)^2 型の各点ごとの選言「f(x) = 0 ∨ f(x) = x」を全体の場合分けに使えないこと
    let mut k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    let (c0, h0, _c1, _hs, _) = k
        .split_em(ROOT, cl(1, vec![Lit::eq(f(x())), Lit::eq(f(x()).sub(&x()))]))
        .unwrap();
    assert!(k.split_components(c0, h0).is_err(), "同じ変数を共有する選言は分けられない");
    // 変数を共有しない選言は分けられる: ∀x,y. f(x) = 0 ∨ f(y) = y
    let mut k2 = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    let (d0, g0, _d1, _gs, _) = k2.split_em(ROOT, cl(2, vec![Lit::eq(f(x())), Lit::eq(f(y()).sub(&y()))])).unwrap();
    let ch = k2.split_components(d0, g0).unwrap();
    assert_eq!(ch.len(), 2);
    let hyps: Vec<Clause> = ch.iter().map(|(_, h)| k2.clause(*h).clone()).collect();
    assert!(hyps.contains(&cl(2, vec![Lit::eq(f(x()))])));
    assert!(hyps.contains(&cl(2, vec![Lit::eq(f(y()).sub(&y()))])));
    // 同じ枝は二度分けられない
    assert!(k2.split_components(d0, g0).is_err());
}

#[test]
fn constants_are_scoped_to_their_branch() {
    let mut k = k_simple();
    let a = k.axiom();
    let (c0, _h0, c1, _hs, consts) = k.split_em(ROOT, cl(1, vec![Lit::eq(f(x()).sub(&x()))])).unwrap();
    assert_eq!(consts.len(), 1);
    let ac = Poly::cnst(consts[0]);
    // 子1 では使える
    assert!(k.instantiate(c1, a, vec![ac.clone(), c(0)], 0).is_ok());
    // 兄弟の子0 や親では使えない
    assert!(k.instantiate(c0, a, vec![ac.clone(), c(0)], 0).is_err());
    assert!(k.instantiate(ROOT, a, vec![ac.clone(), c(0)], 0).is_err());
    // 子1 の事実を子0 で使えない
    let p = k.instantiate(c1, a, vec![x(), c(0)], 1).unwrap();
    assert!(k.lincomb(c0, 1, vec![(c(1), p, 0)]).is_err());
}

#[test]
fn merge_rules() {
    let mut k = k_simple();
    let a = k.axiom();
    let (c0, _h0, c1, _hs, consts) = k.split_em(ROOT, cl(0, vec![Lit::eq(f(c(1)).sub(&c(1)))])).unwrap();
    assert!(consts.is_empty());
    let p0 = k.instantiate(c0, a, vec![x(), c(0)], 1).unwrap();
    let p1 = k.instantiate(c1, a, vec![x(), c(0)], 1).unwrap();
    let p1b = k.instantiate(c1, a, vec![c(0), x()], 1).unwrap(); // 同じ内容（x+0 と 0+x）
    let m = k.merge(ROOT, vec![Some(p0), Some(p1b)]).unwrap();
    assert_eq!(k.fact(m).branch(), ROOT);
    let _ = p1;
    // 内容が違うと不可
    let q1 = k.instantiate(c1, a, vec![x(), x()], 1).unwrap();
    assert!(k.merge(ROOT, vec![Some(p0), Some(q1)]).is_err());
    // 閉じていない子を None にできない
    assert!(k.merge(ROOT, vec![Some(p0), None]).is_err());
    // 子の定数を含む事実は親に持ち上げられない
    let mut k2 = k_simple();
    let a2 = k2.axiom();
    let (e0, _g0, e1, _gs, cs) = k2.split_em(ROOT, cl(1, vec![Lit::eq(f(x()).sub(&x()))])).unwrap();
    let ac = Poly::cnst(cs[0]);
    let r1 = k2.instantiate(e1, a2, vec![ac.clone(), c(0)], 0).unwrap();
    let r0 = k2.weaken(e0, a2, vec![], 2);
    assert!(r0.is_ok());
    let _ = r1;
    // 子0 では ac は使えないので、同じ節を子0 で作れない → merge 不可
    assert!(k2.instantiate(e0, a2, vec![ac, c(0)], 0).is_err());
}

#[test]
fn merge_with_closed_child() {
    let mut k = k_simple();
    let a = k.axiom();
    let (c0, _h0, c1, hs, _) = k.split_em(ROOT, cl(0, vec![Lit::eq(f(c(0)))])).unwrap();
    let p00 = k.instantiate(c1, a, vec![c(0), c(0)], 0).unwrap();
    let r = k.resolve(c1, p00, 0, hs[0], 0).unwrap();
    assert!(k.clause(r).is_false());
    let p = k.instantiate(c0, a, vec![x(), c(0)], 1).unwrap();
    let m = k.merge(ROOT, vec![Some(p), None]).unwrap();
    assert_eq!(k.fact(m).branch(), ROOT);
}

#[test]
fn verify_solution_rule() {
    let k = k_simple();
    assert!(k.verify_solution(&x()).is_ok());
    assert!(k.verify_solution(&c(0)).is_err());
    assert!(k.verify_solution(&x().neg()).is_err());
    // f(x+y) = x + f(y) の解は x + c（c は任意）
    let k2 = Kernel::new(f(x().add(&y())), x().add(&f(y()))).unwrap();
    let fam = k2.verify_solution(&x().add(&f(c(0)))).unwrap();
    assert_eq!(fam.params().len(), 1);
    // パラメータは独立な記号として扱う: x + f(0)^2 も解（c^2 も任意の非負数だが、記号的に恒等式）
    assert!(k2.verify_solution(&x().add(&f(c(0)).pow(2))).is_ok());
    // f(x+y) = f(x) + f(y) では x + c は c = 0 のときだけ解なので、パラメータ付きでは不可
    let k3 = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    assert!(k3.verify_solution(&x().add(&f(c(0)))).is_err());
    assert!(k3.verify_solution(&x().mul(&f(c(1)))).is_ok());
    // x を含む f の原子は不可
    assert!(k.verify_solution(&f(x())).is_err());
    assert!(k.verify_solution(&y()).is_err());
}

#[test]
fn complete_proof_for_simple_equation() {
    let mut k = k_simple();
    let a = k.axiom();
    let p = k.instantiate(ROOT, a, vec![x(), c(0)], 1).unwrap(); // f(x) = x
    let fam = k.verify_solution(&x()).unwrap();
    let concl = k.conclude();
    assert!(!concl.complete);
    // 形が違う事実では確定できない
    let fam0 = k.verify_solution(&x()).unwrap();
    let bad = k.instantiate(ROOT, a, vec![x(), x()], 1).unwrap();
    assert!(k.mark_solution(ROOT, bad, fam0).is_err());
    k.mark_solution(ROOT, p, fam).unwrap();
    let concl = k.conclude();
    assert!(concl.complete);
    assert_eq!(concl.families.len(), 1);
}

#[test]
fn facts_from_another_kernel_are_rejected() {
    let mut k1 = k_simple();
    let mut k2 = k_simple();
    let a1 = k1.axiom();
    let _ = k2.axiom();
    assert!(k2.instantiate(ROOT, a1, vec![x(), c(0)], 1).is_err());
    let fam = k1.verify_solution(&x()).unwrap();
    let p2 = {
        let a2 = k2.axiom();
        k2.instantiate(ROOT, a2, vec![x(), c(0)], 1).unwrap()
    };
    assert!(k2.mark_solution(ROOT, p2, fam).is_err());
    let _ = k1.instantiate(ROOT, a1, vec![x(), c(0)], 1).unwrap();
}

#[test]
fn literal_normalization_is_sound() {
    // 定数倍はリテラルの意味を変えない範囲でだけ正規化される
    assert_eq!(Lit::eq(x().scale(&q(-3))), Lit::eq(x()));
    assert_eq!(Lit::ge(x().scale(&q(3))), Lit::ge(x()));
    assert_ne!(Lit::ge(x().scale(&q(-3))), Lit::ge(x()));
    assert_ne!(Lit::gt(x().neg()), Lit::gt(x()));
    assert_eq!(Lit::gt(x().scale(&qf(1, 2))), Lit::gt(x()));
    // 定数リテラル
    assert_eq!(Lit::eq(c(1)).truth(), Some(false));
    assert_eq!(Lit::ge(c(0)).truth(), Some(true));
    assert_eq!(Lit::gt(c(0)).truth(), Some(false));
    assert_eq!(Lit::ne(c(0)).truth(), Some(false));
    // 否定
    assert_eq!(Lit::gt(x()).negate(), Lit::ge(x().neg()));
    assert_eq!(Lit::ge(x()).negate(), Lit::gt(x().neg()));
    assert_eq!(Lit::eq(x()).negate(), Lit::ne(x()));
}

#[test]
fn abandon_split_rule() {
    let mut k = k_simple();
    let a = k.axiom();
    let (c0, _h0, c1, hs, consts) = k.split_em(ROOT, cl(1, vec![Lit::eq(f(x()).sub(&x()))])).unwrap();
    let ac = Poly::cnst(consts[0]);
    let p1 = k.instantiate(c1, a, vec![ac.clone(), c(0)], 0).unwrap();
    let _ = hs;
    let p0 = k.instantiate(c0, a, vec![x(), c(0)], 1).unwrap();
    k.abandon_split(ROOT).unwrap();
    // 子孫の枝・事実・定数はもう使えない
    assert!(k.instantiate(c1, a, vec![x(), c(0)], 1).is_err());
    assert!(k.lincomb(ROOT, 1, vec![(c(1), p0, 0)]).is_err());
    assert!(k.lincomb(ROOT, 0, vec![(c(1), p1, 0)]).is_err());
    assert!(k.instantiate(ROOT, a, vec![ac, c(0)], 0).is_err());
    // 根は再び葉で、別の場合分けができる
    assert!(k.branch(ROOT).children().is_empty());
    let (d0, _, d1, _, _) = k.split_em(ROOT, cl(0, vec![Lit::eq(f(c(0)))])).unwrap();
    assert!(k.lincomb(d0, 1, vec![(c(1), p0, 0)]).is_err(), "取り消した枝の事実は新しい子でも使えない");
    let _ = d1;
    // 取り消した枝の解の確定は結論に影響しない
    let concl = k.conclude();
    assert!(!concl.complete);
    // 二度目の取り消しは可能、場合分けのない枝の取り消しは不可
    k.abandon_split(ROOT).unwrap();
    assert!(k.abandon_split(ROOT).is_err());
}

#[test]
fn abandon_split_refused_after_merge() {
    let mut k = k_simple();
    let a = k.axiom();
    let (c0, _h0, c1, _hs, _) = k.split_em(ROOT, cl(0, vec![Lit::eq(f(c(1)).sub(&c(1)))])).unwrap();
    let p0 = k.instantiate(c0, a, vec![x(), c(0)], 1).unwrap();
    let p1 = k.instantiate(c1, a, vec![x(), c(0)], 1).unwrap();
    let m = k.merge(ROOT, vec![Some(p0), Some(p1)]).unwrap();
    assert!(k.abandon_split(ROOT).is_err());
    assert!(k.lincomb(ROOT, 1, vec![(c(1), m, 0)]).is_ok());
}

// ---------------------------------------------------------------------------
// 区分的な解

fn abs_pieces() -> (Vec<fe_kernel::Q>, Vec<Poly>) {
    (vec![q(0)], vec![x().neg(), c(0), x()])
}

#[test]
fn piecewise_verification() {
    // f(xy) = f(x)f(y) は |x| を解にもつ
    let k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    let (b, p) = abs_pieces();
    assert!(k.verify_piecewise(b.clone(), p.clone()).is_ok());
    // f(x + y) = f(x) + f(y) は |x| を解にもたない
    let k2 = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    assert!(k2.verify_piecewise(b.clone(), p.clone()).is_err());
    // f(x+y) = x + y では x（区分なし相当）は解、|x| は解でない
    let k3 = k_simple();
    assert!(k3.verify_piecewise(vec![q(0)], vec![x(), c(0), x()]).is_ok());
    assert!(k3.verify_piecewise(b.clone(), p.clone()).is_err());
    // 点の値だけ違うものは解でない
    assert!(k3.verify_piecewise(vec![q(0)], vec![x(), c(1), x()]).is_err());
    // 形式の誤り
    assert!(k.verify_piecewise(vec![q(1), q(0)], vec![x(), c(0), x(), c(0), x()]).is_err());
    assert!(k.verify_piecewise(vec![q(0)], vec![x(), x()]).is_err());
    assert!(k.verify_piecewise(vec![q(0)], vec![f(x()), c(0), x()]).is_err());
}

/// 任意の区間をもつ族（病的な解の存在）: x ≥ 0 で f(x) = x、x < 0 で任意の値など
#[test]
fn arbitrary_family_verification() {
    use fe_kernel::ArbPiece::{Choice, Fixed, Free, NonNeg, NonPos};
    let x2 = || x().pow(2);
    let y2 = || y().pow(2);
    // f(x² + f(y²)) = x² + y²: 負の側は使われないので任意
    let k = Kernel::new(f(x2().add(&f(y2()))), x2().add(&y2())).unwrap();
    assert!(k.verify_arbitrary(vec![q(0)], vec![Free, c(0).into_fixed(), Fixed(x())]).is_ok());
    // 正の側を任意にすると解でない
    assert!(k.verify_arbitrary(vec![q(0)], vec![Fixed(x()), c(0).into_fixed(), Free]).is_err());
    // f(f(x) + f(y)²) = f(x) + f(y)²: 負の側は 0 以上なら任意（引数がいつも 0 以上）、0 以下や任意では示せない
    let k2 = Kernel::new(f(f(x()).add(&f(y()).pow(2))), f(x()).add(&f(y()).pow(2))).unwrap();
    assert!(k2.verify_arbitrary(vec![q(0)], vec![NonNeg, c(0).into_fixed(), Fixed(x())]).is_ok());
    assert!(k2.verify_arbitrary(vec![q(0)], vec![NonPos, c(0).into_fixed(), Fixed(x())]).is_err());
    assert!(k2.verify_arbitrary(vec![q(0)], vec![Free, c(0).into_fixed(), Fixed(x())]).is_err());
    // f(x f(x) + y f(y)) = x f(x) + y f(y): 負の側は 0 以下なら任意（t·f(t) ≥ 0）
    let k3 = Kernel::new(f(x().mul(&f(x())).add(&y().mul(&f(y())))), x().mul(&f(x())).add(&y().mul(&f(y())))).unwrap();
    assert!(k3.verify_arbitrary(vec![q(0)], vec![NonPos, c(0).into_fixed(), Fixed(x())]).is_ok());
    assert!(k3.verify_arbitrary(vec![q(0)], vec![NonNeg, c(0).into_fixed(), Fixed(x())]).is_err());
    // f(x² + f(y)²) = f(x)² + y²: 負の側は各点で x か −x（f(t)² = t²）。0 か x では解でない
    let k4 = Kernel::new(f(x2().add(&f(y()).pow(2))), f(x()).pow(2).add(&y2())).unwrap();
    assert!(k4.verify_arbitrary(vec![q(0)], vec![Choice(x(), x().neg()), c(0).into_fixed(), Fixed(x())]).is_ok());
    assert!(k4.verify_arbitrary(vec![q(0)], vec![Choice(x(), c(0)), c(0).into_fixed(), Fixed(x())]).is_err());
    // 加法性 f(x + y) = f(x) + f(y) では、どの区間を任意にしても解でない
    let k5 = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    for pc in [Free, NonNeg, NonPos, Choice(x(), x().neg())] {
        assert!(k5.verify_arbitrary(vec![q(0)], vec![pc.clone(), c(0).into_fixed(), Fixed(x())]).is_err());
        assert!(k5.verify_arbitrary(vec![q(0)], vec![Fixed(x()), c(0).into_fixed(), pc]).is_err());
    }
    // 形式の誤り: 任意の区間がない、点の区間を任意にする、同じ式の選択
    assert!(k.verify_arbitrary(vec![q(0)], vec![Fixed(x()), c(0).into_fixed(), Fixed(x())]).is_err());
    assert!(k.verify_arbitrary(vec![q(0)], vec![Fixed(x()), Free, Free]).is_err());
    assert!(k.verify_arbitrary(vec![q(0)], vec![Choice(x(), x()), c(0).into_fixed(), Fixed(x())]).is_err());
}

#[test]
fn rational_split_rule() {
    let sc = |p: Poly, a: i64, b: i64| p.scale(&qf(a, b));
    // f(2f(x)) = x + f(x): 有理数で x、無理数で −x/2（無理数 t では 2f(t) = −t も無理数）
    let k = Kernel::new(f(f(x()).scale(&q(2))), x().add(&f(x()))).unwrap();
    assert!(k.verify_rational_split(x(), sc(x(), -1, 2)).is_ok());
    assert!(k.verify_rational_split(sc(x(), -1, 2), x()).is_ok());
    // 無理数で −x は解でない
    assert!(k.verify_rational_split(x(), x().neg()).is_err());
    // データベースにない同じ型: f(3f(x)) = 2x + f(x) は有理数で x、無理数で −2x/3
    let k1 = Kernel::new(f(f(x()).scale(&q(3))), x().scale(&q(2)).add(&f(x()))).unwrap();
    assert!(k1.verify_rational_split(x(), sc(x(), -2, 3)).is_ok());
    assert!(k1.verify_rational_split(x(), sc(x(), -1, 2)).is_err());
    // 引数が xy の形（x, y が無理数でも xy は有理数になりうる。xy と 2xy は同時に有理数か無理数かで連動する）:
    // f(f(xy) + f(xy)) = xy + f(xy)
    let xy = || x().mul(&y());
    let k2 = Kernel::new(f(f(xy()).scale(&q(2))), xy().add(&f(xy()))).unwrap();
    assert!(k2.verify_rational_split(x(), sc(x(), -1, 2)).is_ok());
    assert!(k2.verify_rational_split(x(), x().neg()).is_err());
    // 2 変数: f(f(x) + 2f(y)²) = f(x) + 2y f(y) は、有理数で x、無理数で 0
    let k3 = Kernel::new(f(f(x()).add(&f(y()).pow(2).scale(&q(2)))), f(x()).add(&y().mul(&f(y())).scale(&q(2)))).unwrap();
    assert!(k3.verify_rational_split(x(), c(0)).is_ok());
    assert!(k3.verify_rational_split(c(0), x()).is_err());
    // 引数が r·u + s の形で r が 0 になりうる: f(x + x f(y)) = f(x) + f(x) f(y)（x が無理数、y = −1 のとき引数は 0）
    let k4 = Kernel::new(f(x().add(&x().mul(&f(y())))), f(x()).add(&f(x()).mul(&f(y())))).unwrap();
    assert!(k4.verify_rational_split(x(), c(0)).is_ok());
    // 解でないもの: 加法性 f(x + y) = f(x) + f(y)、f(x + y) = f(x) + y（解は x + c だけ）
    let k5 = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    for (g1, g2) in [(x(), c(0)), (c(0), x()), (x(), x().scale(&q(2))), (x().add(&c(1)), x())] {
        assert!(k5.verify_rational_split(g1, g2).is_err());
    }
    let k6 = Kernel::new(f(x().add(&y())), f(x()).add(&y())).unwrap();
    for (g1, g2) in [(x(), x().add(&c(1))), (x().add(&c(1)), x()), (x(), c(0))] {
        assert!(k6.verify_rational_split(g1, g2).is_err());
    }
    // 形式の誤り: 同じ式、x 以外の変数、f を含む式
    assert!(k.verify_rational_split(x(), x()).is_err());
    assert!(k.verify_rational_split(x(), y()).is_err());
    assert!(k.verify_rational_split(x(), f(x())).is_err());
}

trait IntoFixed {
    fn into_fixed(self) -> fe_kernel::ArbPiece;
}
impl IntoFixed for Poly {
    fn into_fixed(self) -> fe_kernel::ArbPiece {
        fe_kernel::ArbPiece::Fixed(self)
    }
}

#[test]
fn piecewise_marking() {
    let mut k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    // 仮定として A: x < 0 ∨ f(x) = x,  B: x > 0 ∨ f(x) = −x,  C: f(0) = 0 を置く
    let (a0, ha, _, _, _) = k.split_em(ROOT, cl(1, vec![Lit::gt(x().neg()), Lit::eq(f(x()).sub(&x()))])).unwrap();
    let (b0, hb, _, _, _) = k.split_em(a0, cl(1, vec![Lit::gt(x()), Lit::eq(f(x()).add(&x()))])).unwrap();
    let (c0, hc, _, _, _) = k.split_em(b0, cl(0, vec![Lit::eq(f(c(0)))])).unwrap();
    let (b, p) = abs_pieces();
    let fam = k.verify_piecewise(b.clone(), p.clone()).unwrap();
    // 区間の順序は (−∞,0), {0}, (0,∞)
    assert!(k.mark_piecewise(c0, vec![ha, hc, hb], fam.clone()).is_err(), "区間と事実の対応が違う");
    k.mark_piecewise(c0, vec![hb, hc, ha], fam).unwrap();
    let concl = k.conclude();
    assert_eq!(concl.pw_families.len(), 1);
    assert!(!concl.complete, "他の枝が開いている");
}

#[test]
fn piecewise_marking_rejects_insufficient_conditions() {
    let mut k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    // x > 1 ∨ f(x) = x は (0, ∞) 全体では f(x) = x を与えない
    let (a0, ha, _, _, _) = k.split_em(ROOT, cl(1, vec![Lit::gt(x().sub(&c(1))), Lit::eq(f(x()).sub(&x()))])).unwrap();
    let (b0, hb, _, _, _) = k.split_em(a0, cl(1, vec![Lit::gt(x()), Lit::eq(f(x()).add(&x()))])).unwrap();
    let (c0, hc, _, _, _) = k.split_em(b0, cl(0, vec![Lit::eq(f(c(0)))])).unwrap();
    let (b, p) = abs_pieces();
    let fam = k.verify_piecewise(b, p).unwrap();
    assert!(k.mark_piecewise(c0, vec![hb, hc, ha], fam).is_err());
}

#[test]
fn piecewise_literal_falsity() {
    use fe_kernel::piecewise::PwFamily;
    let _ = std::mem::size_of::<PwFamily>();
    let k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    let fam = k.verify_piecewise(vec![q(0)], vec![x().neg(), c(0), x()]).unwrap();
    assert_eq!(fam.interval(0), (None, Some(q(0))));
    assert_eq!(fam.interval(1), (Some(q(0)), Some(q(0))));
    assert_eq!(fam.interval(2), (Some(q(0)), None));
}

#[test]
fn cauchy_bounded_rule() {
    // f(x + y) = f(x) + f(y) を例に、A と B を仮定として置く
    let mut k = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    let f0 = f(c(0));
    let a_cl = cl(2, vec![Lit::eq(f(x().add(&y())).sub(&f(x())).sub(&f(y())).add(&f0))]);
    let (a0, ha, _, _, _) = k.split_em(ROOT, a_cl).unwrap();
    let b_cl = cl(1, vec![Lit::gt(x().neg()), Lit::ge(f(x()).sub(&c(3)))]);
    let (b0, hb, _, _, _) = k.split_em(a0, b_cl).unwrap();
    let r = k.cauchy_bounded(b0, ha, hb).unwrap();
    let g = f(c(1)).sub(&f0).mul(&x()).add(&f0);
    assert_eq!(*k.clause(r), cl(1, vec![Lit::eq(f(x()).sub(&g))]));
    // 上に有界でもよい
    let (c0, hc, _, _, _) = k.split_em(b0, cl(1, vec![Lit::gt(x().neg()), Lit::ge(f(x()).neg().add(&f(c(2))))])).unwrap();
    assert!(k.cauchy_bounded(c0, ha, hc).is_ok());
    // 形の誤り: 加法性でない・条件が x > 0・x を含む境界・逆順
    let (d0, hd, _, _, _) = k.split_em(c0, cl(1, vec![Lit::gt(x()), Lit::ge(f(x()))])).unwrap();
    assert!(k.cauchy_bounded(d0, ha, hd).is_err());
    let (e0, he, _, _, _) = k.split_em(d0, cl(1, vec![Lit::gt(x().neg()), Lit::ge(f(x()).sub(&x()))])).unwrap();
    assert!(k.cauchy_bounded(e0, ha, he).is_err());
    assert!(k.cauchy_bounded(e0, hb, ha).is_err());
    let (g0, hg, _, _, _) = k.split_em(e0, cl(2, vec![Lit::eq(f(x().add(&y())).sub(&f(x())).sub(&f(y())))])).unwrap();
    assert!(k.cauchy_bounded(g0, hg, hb).is_err(), "f(0) の項がない形は受け付けない");
}

#[test]
fn import_lemma_rule() {
    use std::rc::Rc;
    // 補題: f(x + y) = x + f(y) の解は f(x) = x + f(0)
    let mut l = Kernel::new(f(x().add(&y())), x().add(&f(y()))).unwrap();
    let la = l.axiom();
    let p = l.instantiate(ROOT, la, vec![x(), c(0)], 1).unwrap();
    let fam = l.verify_solution(&x().add(&f(c(0)))).unwrap();
    l.mark_solution(ROOT, p, fam).unwrap();
    assert!(l.conclude().complete);
    let l = Rc::new(l);
    // 本体: 同じ方程式の事実（公理）から取り込む
    let mut k = Kernel::new(f(x().add(&y())), x().add(&f(y()))).unwrap();
    let ka = k.axiom();
    let r = k.import_lemma(ROOT, ka, l.clone()).unwrap();
    assert_eq!(*k.clause(r), cl(1, vec![Lit::eq(f(x()).sub(&x()).sub(&f(c(0))))]));
    // 方程式が一致しない事実からは取り込めない
    let other = k.instantiate(ROOT, ka, vec![x(), x()], 2).unwrap();
    assert!(k.import_lemma(ROOT, other, l.clone()).is_err());
    // 完全解決していない補題は使えない
    let l2 = Rc::new(Kernel::new(f(x().add(&y())), x().add(&f(y()))).unwrap());
    assert!(k.import_lemma(ROOT, ka, l2).is_err());
    // 自分自身は補題にできない（別の Rc でも id で判定）
    let mut k3 = Kernel::new(f(x().add(&y())), x().add(&f(y()))).unwrap();
    let k3a = k3.axiom();
    let _ = k3.instantiate(ROOT, k3a, vec![x(), c(0)], 1).unwrap();
    // 複数の葉（0 と x）: f(xy) = x f(y) ではなく f(x)f(y) = f(xy) 型の代わりに、場合分けで 2 つの葉を作る
    let mut l3 = Kernel::new(f(x().add(&f(y()))), f(x()).add(&f(y()))).unwrap();
    let (c0, h0, c1, h1s, _) = l3.split_em(ROOT, cl(1, vec![Lit::eq(f(x()))])).unwrap();
    let _ = (c0, h0, c1, h1s);
    assert!(!l3.conclude().complete);
}

#[test]
fn verify_additive_rule() {
    // f(x + y) = f(x) + f(y): 任意の加法的関数が解（g = 0）
    let k = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_ok());
    // 定数を足したものは解ではない（f(x+y) = f(x) + f(y) で c = 2c は一般には不成立）
    assert!(k.verify_additive(&f(c(0))).is_err());
    // f(x + f(y)) = f(x) + f(f(y)): 入れ子の f も展開できる
    let k = Kernel::new(f(x().add(&f(y()))), f(x()).add(&f(f(y())))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_ok());
    // f(x + y) + f(0) = f(x) + f(y): A + c（c は任意）が解
    let k = Kernel::new(f(x().add(&y())).add(&f(c(0))), f(x()).add(&f(y()))).unwrap();
    assert!(k.verify_additive(&f(c(0))).is_ok());
    // f(2x + 3y) = 2f(x) + 3f(y): 有理数係数は外に出せる
    let k = Kernel::new(f(x().scale(&q(2)).add(&y().scale(&q(3)))), f(x()).scale(&q(2)).add(&f(y()).scale(&q(3)))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_ok());
    // 誤り: f(xy) = f(x)f(y)（加法的関数のすべてが解ではない）
    let k = Kernel::new(f(x().mul(&y())), f(x()).mul(&f(y()))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_err());
    // 誤り: f(x·y) = x·f(y)（A(xy) と x·A(y) は別の記号。実数倍は外に出せない）
    let k = Kernel::new(f(x().mul(&y())), x().mul(&f(y()))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_err());
    // 誤り: f(x + f(y)) = f(x) + f(y)（A(A(y)) = A(y) は一般には不成立）
    let k = Kernel::new(f(x().add(&f(y()))), f(x()).add(&f(y()))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_err());
    // 誤り: f(x^2) = x·f(x)
    let k = Kernel::new(f(x().pow(2)).add(&f(y()).sub(&f(y()))), x().mul(&f(x()))).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_err());
    // 族の式に f(x) や y は使えない
    let k = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    assert!(k.verify_additive(&f(x())).is_err());
    assert!(k.verify_additive(&y()).is_err());
}

#[test]
fn mark_additive_rule() {
    // f(x + y) + f(0) = f(x) + f(y): 公理そのものが「f − f(0) は加法的」
    let mut k = Kernel::new(f(x().add(&y())).add(&f(c(0))), f(x()).add(&f(y()))).unwrap();
    let ax = k.axiom();
    let fam = k.verify_additive(&f(c(0))).unwrap();
    // 形の違う事実（x と y を入れ替えただけの例化は同じ節。0 を代入した 1 変数の事実は不可）
    let p0 = k.instantiate(ROOT, ax, vec![x(), c(0)], 1).unwrap();
    assert!(k.mark_additive(ROOT, p0, fam.clone()).is_err());
    // g が違う族とは合わない
    let k2 = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    let fam0 = k2.verify_additive(&Poly::zero()).unwrap();
    assert!(k.mark_additive(ROOT, ax, fam0).is_err(), "別の検証核の族");
    // 正しい使い方
    k.mark_additive(ROOT, ax, fam.clone()).unwrap();
    let concl = k.conclude();
    assert!(concl.complete);
    assert_eq!(concl.add_families.len(), 1);
    assert!(concl.families.is_empty());
    // 二重の確定・確定した葉の場合分けは不可
    assert!(k.mark_additive(ROOT, ax, fam).is_err());
    assert!(k.split_em(ROOT, cl(1, vec![Lit::eq(f(x()))])).is_err());

    // 場合分けの中の葉: f(x + y) = f(x) + f(y) で、f ≡ 0 の枝と、そうでない枝（加法的）
    let mut k = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    let ax = k.axiom();
    let fam = k.verify_additive(&Poly::zero()).unwrap();
    let (c0, h0, c1, _, _) = k.split_em(ROOT, cl(1, vec![Lit::eq(f(x()))])).unwrap();
    assert!(k.mark_additive(ROOT, ax, fam.clone()).is_err(), "葉ではない");
    let zero = k.verify_solution(&Poly::zero()).unwrap();
    k.mark_solution(c0, h0, zero).unwrap();
    assert!(!k.conclude().complete);
    k.mark_additive(c1, ax, fam).unwrap();
    let concl = k.conclude();
    assert!(concl.complete);
    assert_eq!((concl.families.len(), concl.add_families.len()), (1, 1));
}

#[test]
fn import_lemma_refuses_additive_leaves() {
    use std::rc::Rc;
    // 加法的な族で確定した補題からは「f(x) = g(x)」の選言を作れない
    let mut l = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    let la = l.axiom();
    let fam = l.verify_additive(&Poly::zero()).unwrap();
    l.mark_additive(ROOT, la, fam).unwrap();
    assert!(l.conclude().complete);
    let l = Rc::new(l);
    let mut k = Kernel::new(f(x().add(&y())), f(x()).add(&f(y()))).unwrap();
    let ka = k.axiom();
    assert!(k.import_lemma(ROOT, ka, l).is_err());
}

#[test]
fn additive_kinds_rule() {
    use fe_kernel::AddKind;
    // f(x + f(y)) = f(x) + y: A(A(y)) = y を満たす加法的関数（対合）はすべて解。条件なしの A は解ではない
    let mut k = Kernel::new(f(x().add(&f(y()))), f(x()).add(&y())).unwrap();
    assert!(k.verify_additive(&Poly::zero()).is_err());
    assert!(k.verify_additive_kind(&Poly::zero(), AddKind::Projection).is_err());
    let fam = k.verify_additive_kind(&Poly::zero(), AddKind::Involution).unwrap();
    assert!(k.verify_additive_kind(&f(c(0)), AddKind::Involution).is_err(), "条件つきは g = 0 に限る");
    // f(x + f(y)) = f(x) + f(y): 射影（A(A(y)) = A(y)）はすべて解、対合は解ではない
    let k2 = Kernel::new(f(x().add(&f(y()))), f(x()).add(&f(y()))).unwrap();
    assert!(k2.verify_additive_kind(&Poly::zero(), AddKind::Projection).is_ok());
    assert!(k2.verify_additive_kind(&Poly::zero(), AddKind::Involution).is_err());
    // f(f(x) + f(y)) = x + y: 対合はすべて解
    let k3 = Kernel::new(f(f(x()).add(&f(y()))), x().add(&y())).unwrap();
    assert!(k3.verify_additive_kind(&Poly::zero(), AddKind::Involution).is_ok());
    // f(x·f(y)) = y·f(x) は対合でも成り立たない（実数倍は外に出せない）
    let k4 = Kernel::new(f(x().mul(&f(y()))), y().mul(&f(x()))).unwrap();
    assert!(k4.verify_additive_kind(&Poly::zero(), AddKind::Involution).is_err());

    // 確定: 加法性と f(f(x)) = x の両方の事実が要る（ここでは場合分けの仮定として与える）
    let add = cl(2, vec![Lit::eq(f(x().add(&y())).sub(&f(x())).sub(&f(y())))]);
    let (b0, ha, _, _, _) = k.split_em(ROOT, add).unwrap();
    let (b1, hi, _, _, _) = k.split_em(b0, cl(1, vec![Lit::eq(f(f(x())).sub(&x()))])).unwrap();
    assert!(k.mark_additive(b1, ha, fam.clone()).is_err(), "条件つきの族は条件の事実なしでは確定できない");
    assert!(k.mark_additive_constrained(b1, ha, ha, fam.clone()).is_err(), "条件の事実の形が違う");
    let (b2, hp, _, _, _) = k.split_em(b1, cl(1, vec![Lit::eq(f(f(x())).sub(&f(x())))])).unwrap();
    assert!(k.mark_additive_constrained(b2, ha, hp, fam.clone()).is_err(), "射影の条件では対合の族を確定できない");
    k.mark_additive_constrained(b2, ha, hi, fam).unwrap();
    let concl = k.conclude();
    assert_eq!(concl.add_families.len(), 1);
    assert!(!concl.complete, "排中律の他の枝が開いている");
}

/// 規則 AffineXY: f(a·xy + g(x)) = a·x·f(y) + h(x) の型から f は 1 次（x と y の役割が逆でもよい）。形が違えば拒否
#[test]
fn affine_xy_rule() {
    let want = |k: &mut Kernel, ok: bool, name: &str| {
        let a = k.axiom();
        let r = k.affine_xy(ROOT, a);
        assert_eq!(r.is_ok(), ok, "{}", name);
        if let Ok(fact) = r {
            let concl = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(fact), cl(1, vec![Lit::eq(concl)]), "{}", name);
        }
    };
    // f(x f(x) + xy) = f(x)² + x f(y)
    let mut k1 = Kernel::new(f(x().mul(&f(x())).add(&x().mul(&y()))), f(x()).pow(2).add(&x().mul(&f(y())))).unwrap();
    want(&mut k1, true, "基本の形");
    // a = 2: f(2xy + x²) = 2x f(y) + x
    let mut k2 = Kernel::new(f(x().mul(&y()).scale(&q(2)).add(&x().pow(2))), x().mul(&f(y())).scale(&q(2)).add(&x())).unwrap();
    want(&mut k2, true, "係数 a = 2");
    // 役割が逆: f(xy + y²) = y f(x) + y
    let mut k3 = Kernel::new(f(x().mul(&y()).add(&y().pow(2))), y().mul(&f(x())).add(&y())).unwrap();
    want(&mut k3, true, "x と y の役割が逆");
    // 係数が合わない: f(xy + x) = 2x f(y)
    let mut k4 = Kernel::new(f(x().mul(&y()).add(&x())), x().mul(&f(y())).scale(&q(2))).unwrap();
    want(&mut k4, false, "f(y) の係数が合わない");
    // h が y を含む: f(xy + x) = x f(y) + y
    let mut k5 = Kernel::new(f(x().mul(&y()).add(&x())), x().mul(&f(y())).add(&y())).unwrap();
    want(&mut k5, false, "h が y を含む");
    // g が y を含む: f(xy + y) = x f(y)
    let mut k6 = Kernel::new(f(x().mul(&y()).add(&y())), x().mul(&f(y()))).unwrap();
    want(&mut k6, false, "g が y を含む");
    // f の中に y が残る: f(xy + f(y)) = x f(y)
    let mut k7 = Kernel::new(f(x().mul(&y()).add(&f(y()))), x().mul(&f(y()))).unwrap();
    want(&mut k7, false, "g が f(y) を含む");
    // 2 つの f(…y…) をもつ: f(xy + x) = x f(y) + f(y)
    let mut k8 = Kernel::new(f(x().mul(&y()).add(&x())), x().mul(&f(y())).add(&f(y()))).unwrap();
    want(&mut k8, false, "h が f(y) を含む");
    // x ≠ 0 でだけ成り立つ形「x = 0 ∨ f(xy + x²) − x f(y) − x = 0」も受け付ける。条件が y = 0 や x − 1 = 0 なら拒否
    let body = f(x().mul(&y()).add(&x().pow(2))).sub(&x().mul(&f(y()))).sub(&x());
    for (side, ok) in [(x(), true), (y(), false), (x().sub(&c(1)), false)] {
        let mut k9 = Kernel::new(f(x()), f(x())).unwrap();
        let (b0, h0, _, _, _) = k9.split_em(ROOT, cl(2, vec![Lit::eq(side.clone()), Lit::eq(body.clone())])).unwrap();
        assert_eq!(k9.affine_xy(b0, h0).is_ok(), ok, "条件 {:?}", side);
    }
}

/// 規則 AffineFF: f(c·f(x)f(y) + g(x)) = d·y·f(x) + h(x) の型から f は 1 次。形が違えば拒否
#[test]
fn affine_ff_rule() {
    let fx = || f(x());
    let fy = || f(y());
    let concl = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
    let check = |l: Poly, r: Poly, ok: bool, name: &str| {
        let mut k = Kernel::new(l, r).unwrap();
        let a = k.axiom();
        let res = k.affine_ff(ROOT, a);
        assert_eq!(res.is_ok(), ok, "{}", name);
        if let Ok(fact) = res {
            assert_eq!(*k.clause(fact), cl(1, vec![Lit::eq(concl.clone())]), "{}", name);
        }
    };
    // f(f(x)² + f(x)f(y)) = f(x)² + y f(x)
    check(f(fx().pow(2).add(&fx().mul(&fy()))), fx().pow(2).add(&y().mul(&fx())), true, "基本の形");
    // 係数つき: f(2 f(x)f(y) + x) = 3 y f(x) + x²
    check(f(fx().mul(&fy()).scale(&q(2)).add(&x())), y().mul(&fx()).scale(&q(3)).add(&x().pow(2)), true, "係数 c = 2, d = 3");
    // 役割が逆: f(f(x)f(y) + y) = x f(y)
    check(f(fx().mul(&fy()).add(&y())), x().mul(&fy()), true, "x と y の役割が逆");
    // 右辺が x f(y)（別の型）は拒否
    check(f(fx().mul(&fy()).add(&x())), x().mul(&fy()).add(&x()), false, "右辺が x f(y)");
    // g が y を含む
    check(f(fx().mul(&fy()).add(&y())), y().mul(&fx()), false, "g が y を含む");
    // h が f(y) を含む
    check(f(fx().mul(&fy())), y().mul(&fx()).add(&fy()), false, "h が f(y) を含む");
    // y f(x) の項がない
    check(f(fx().mul(&fy()).add(&x())), x().add(&fy()), false, "y f(x) の項がない");
}

/// AdditiveSquare: 「f(x² + y²) − f(x²) − f(y²) = 0」と「f(x²) − x·f(x) = 0」から f(x) = f(1)·x。
/// 前提は f(x² + y²) = x f(x) + y f(y) の公理から作る（P(x, 0) と、公理 − P(x, 0) − P(y, 0)）
#[test]
fn additive_square_rule() {
    let x2 = x().mul(&x());
    let y2 = y().mul(&y());
    let mut k = Kernel::new(f(x2.add(&y2)), x().mul(&f(x())).add(&y().mul(&f(y())))).unwrap();
    let ax = k.axiom();
    // sq: P(x, 0) = f(x²) − x f(x) − 0·f(0)
    let sq = k.instantiate(ROOT, ax, vec![x(), Poly::zero()], 1).unwrap();
    assert_eq!(*k.clause(sq), cl(1, vec![Lit::eq(f(x2.clone()).sub(&x().mul(&f(x()))))]));
    let sqx = k.instantiate(ROOT, sq, vec![x()], 2).unwrap();
    let sqy = k.instantiate(ROOT, sq, vec![y()], 2).unwrap();
    let coef = |fact: Fact, k: &Kernel, want: &Poly| -> Q {
        let p = k.clause(fact).lits()[0].poly().clone();
        let (m, c) = want.terms()[0].clone();
        let c2 = p.terms().iter().find(|(m2, _)| *m2 == m).unwrap().1.clone();
        c2 / c
    };
    let wx = f(x2.clone()).sub(&x().mul(&f(x())));
    let wy = f(y2.clone()).sub(&y().mul(&f(y())));
    let kx = coef(sqx, &k, &wx);
    let ky = coef(sqy, &k, &wy);
    let add = k
        .lincomb(ROOT, 2, vec![(Poly::one(), ax, 0), (Poly::constant(-(q(1) / kx)), sqx, 0), (Poly::constant(-(q(1) / ky)), sqy, 0)])
        .unwrap();
    assert_eq!(*k.clause(add), cl(2, vec![Lit::eq(f(x2.add(&y2)).sub(&f(x2.clone())).sub(&f(y2.clone())))]));
    let concl = f(x()).sub(&f(c(1)).mul(&x()));
    let r = k.additive_square(ROOT, add, sq).unwrap();
    assert_eq!(*k.clause(r), cl(1, vec![Lit::eq(concl)]));
    // 前提の取り違え・形の違う前提は拒否
    assert!(k.additive_square(ROOT, sq, add).is_err(), "前提の取り違え");
    assert!(k.additive_square(ROOT, ax, sq).is_err(), "公理そのもの（f(x²), f(y²) の形でない）");
    let f0 = k.instantiate(ROOT, add, vec![x(), Poly::zero()], 1).unwrap(); // −f(0) = 0
    assert!(k.additive_square(ROOT, add, f0).is_err(), "sq の形でない");
    // f(x²) = x f(x) だけで加法性がない場合（f(x² + y²) = f(x²) + f(y²) ではない 2 変数の事実）は拒否
    let other = k.instantiate(ROOT, ax, vec![x(), x()], 2).unwrap();
    assert!(k.additive_square(ROOT, other, sq).is_err(), "加法性の形でない");
}

#[test]
fn exact_substitution_integer_fraction_and_collision() {
    let big = c(1234567).pow(9);
    let a = x().add(&y().scale(&qf(-3, 7)));
    let p = a.pow(2).add(&f(a.clone())).sub(&Poly::inv(a));
    let b = big.add(&x());
    let v = b.scale(&qf(4, 7));
    assert_eq!(p.subst_vars(&[b.clone(), b]), v.mul(&v).add(&f(v.clone())).sub(&Poly::inv(v)));
    assert_eq!(p.subst_vars(&[c(3), c(7)]), f(c(0)).sub(&Poly::inv(c(0))));
    assert_eq!(x().pow(0), c(1));
    assert_eq!(x().pow(1), x());
    assert_eq!(big.scale(&q(-2)).add(&big), big.neg());
}

#[test]
fn square_shift_checks_the_whole_premise() {
    let check = |a: Poly, b: Poly, ok: bool| {
        let mut k = Kernel::new(a, b).unwrap();
        let ax = k.axiom();
        let got = k.affine_square_shift(ROOT, ax);
        assert_eq!(got.is_ok(), ok);
        if let Ok(fact) = got {
            let p = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(fact), cl(1, vec![Lit::eq(p)]));
        }
        let mut unrelated = k_simple();
        assert!(unrelated.affine_square_shift(ROOT, ax).is_err());
    };
    let sq = y().pow(2);
    let fs = f(y()).pow(2);
    let mix = y().mul(&f(y()));
    let left = |b: Poly| f(f(x()).scale(&qf(-2, 3)).add(&b).add(&c(4)));
    let right = |d: Poly| x().scale(&q(3)).sub(&d).add(&f(c(0)));
    for a in [sq.clone(), fs.clone(), mix.clone(), f(sq.clone())] {
        check(left(a.clone()), right(fs.clone()), true);
        check(left(fs.clone()), right(a), true);
    }
    check(left(sq.clone()), right(mix.clone()), true);
    check(left(mix.clone()), right(mix), false);
    // A(A(x)+y²)=x+A(y²) は非線形な加法的対合 A でも成立する。
    check(left(sq.clone()), right(f(sq.clone())), false);
    check(left(f(sq.clone())), right(sq.clone()), false);
    check(left(sq.clone()), right(fs.clone()).add(&x().mul(&y())), false);
    check(left(sq.clone()), fs.clone(), false);
    check(left(sq.clone().add(&f(x().mul(&y())))), right(fs.clone()), false);
    check(f(sq), right(fs), false);
}

#[test]
fn affine_graph_requires_a_valid_symmetry() {
    let check = |a: Poly, b: Poly, ok: bool| {
        let mut k = Kernel::new(f(a), b).unwrap();
        let ax = k.axiom();
        let got = k.affine_graph(ROOT, ax);
        assert_eq!(got.is_ok(), ok);
        if let Ok(fact) = got {
            let p = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(fact), cl(1, vec![Lit::eq(p)]));
        }
        assert!(k_simple().affine_graph(ROOT, ax).is_err());
    };
    let xx = x().pow(2);
    let xy = x().mul(&y());
    let ff = f(x()).mul(&f(y()));
    let fy = f(x()).mul(&y());
    let xf = x().mul(&f(y()));
    check(xy.add(&xx), ff.add(&xx), true);
    check(fy.add(&xx), xf.add(&f(x()).pow(2)), true);
    check(xf.add(&xx), xy.add(&xx), true);
    check(xf.add(&xx), fy.add(&xx), true);
    check(xy.clone(), ff.clone(), false); // f(t)=t³
    check(xf.clone(), fy.clone(), false); // f(0)=0, f(t)=1/t (t≠0)
    check(xf.add(&x()), fy.add(&xx), true);
    check(xf.add(&x().sub(&c(1))), fy.add(&xx), false);
    check(xy.add(&xx), ff.add(&y()), false);
    check(xy.add(&y()), ff.add(&xx), false);
}

#[test]
fn rank_one_requires_rational_factors_and_nonzero_weight() {
    use fe_kernel::AddKind::RankOne;
    let p = RankOne { a: 0, b: 1, c: 1 };
    let z = Poly::zero();
    let xy = x().mul(&f(y()));
    let rhs = f(x()).mul(&f(y()));
    let mut k = Kernel::new(f(xy.clone()), rhs.clone()).unwrap();
    let fam = k.verify_additive_kind(&z, p).unwrap();
    assert!(k.mark_additive_constrained(ROOT, k.axiom(), k.axiom(), fam).is_err());
    assert!(k.verify_additive_kind(&z, RankOne { a: 0, b: 0, c: 1 }).is_err());
    assert!(k.verify_additive_kind(&x(), p).is_err());
    let k = Kernel::new(f(x().mul(&y())), rhs).unwrap();
    assert!(k.verify_additive_kind(&z, p).is_err()); // P(xy) は P(x)P(y) ではない
    let k = Kernel::new(f(f(x())), f(x())).unwrap();
    assert!(k.verify_additive_kind(&z, p).is_ok());
    assert!(k.verify_additive_kind(&z, RankOne { a: 0, b: 1, c: 0 }).is_err());
}

#[test]
fn affine_product_checks_scales_and_residuals() {
    let check = |l: Poly, r: Poly, good: bool| {
        let mut k = Kernel::new(f(l), r).unwrap();
        let ax = k.axiom();
        let got = k.affine_product(ROOT, ax);
        assert_eq!(got.is_ok(), good);
        if let Ok(fact) = got {
            let p = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(fact), cl(1, vec![Lit::eq(p)]));
        }
        assert!(k_simple().affine_product(ROOT, ax).is_err());
    };
    let xy = x().mul(&y());
    let sq = x().pow(2);
    let mix = x().mul(&f(x()));
    let fy = y().mul(&f(x()));
    check(f(xy.clone()).add(&sq), xy.add(&mix), true);
    check(f(xy.clone()).add(&x()), fy.add(&sq), true);
    check(xy.add(&sq), f(xy.clone()).add(&mix), true);
    check(xy.add(&sq), f(xy.clone()).add(&mix.scale(&q(2))), false); // 導分
    check(f(xy.clone()).add(&sq), xy.add(&f(sq.clone())), false); // 加法的対合
    check(f(xy.clone()).add(&sq).add(&y()), fy.add(&x()), false);
    check(f(xy.clone()).add(&sq), fy.add(&y()), false);
    check(f(xy.clone()), xy, false);
}

#[test]
fn shared_polynomials_preserve_normal_forms() {
    use std::hash::{Hash, Hasher, DefaultHasher};
    let hash = |p: &Poly| { let mut h = DefaultHasher::new(); p.hash(&mut h); h.finish() };
    for i in -6..=6 {
        let a = f(x().sub(&y().pow(2))).scale(&q(i));
        let b = f(x().sub(&y().pow(2))).scale(&Q::new_raw((3*i).into(),3.into()));
        assert_eq!(a,b);
        assert_eq!(hash(&a),hash(&b));
        let d = a.clone();
        assert_eq!(a.subst_vars(&[x(),y()]),d);
        assert_eq!(a.monic().monic(),d.monic());
        assert_eq!(a.sign_normal().sign_normal(),d.sign_normal());
        assert_eq!(a.add(&d.neg()),c(0));
    }
}

#[test]
fn orbit_rejects_degeneracy_and_extra_terms() {
    let check = |l: Poly, r: Poly, ok: bool| {
        let mut k = Kernel::new(f(l),r).unwrap();
        let ax = k.axiom();
        let res = k.affine_orbit(ROOT,ax);
        assert_eq!(res.is_ok(),ok);
        if let Ok(t) = res {
            let p = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(t),cl(1,vec![Lit::eq(p)]));
        }
        assert!(k_simple().affine_orbit(ROOT,ax).is_err());
    };
    let m = y().mul(&f(y()));
    let u = y().pow(2);
    let v = f(y()).pow(2);
    check(x().add(&v), f(x()).add(&m), true);
    check(x().pow(2).add(&m), f(x()).pow(2).add(&u), true);
    check(f(x()).add(&m), x().add(&m), true);
    check(x().add(&m), f(x()).add(&m), false); // 0 以外で零の関数
    check(x().add(&v), f(x()).add(&v), false); // 有理数値射影
    check(x().add(&v).add(&x().mul(&y())), f(x()).add(&m), false);
    check(x().add(&v), f(x()).add(&m).add(&f(u.clone())), false);
    check(f(x()).add(&m), f(x()).add(&m), false);
    check(x().pow(2).add(&v), f(x()).add(&m), false);
}

#[test]
fn linear_ray_checks_support_and_polarization() {
    let check = |arg: Poly, rhs: Poly, ok: bool| {
        let mut k = Kernel::new(f(arg),rhs).unwrap();
        let ax = k.axiom();
        let res = k.linear_ray(ROOT,ax);
        assert_eq!(res.is_ok(),ok);
        if let Ok(t) = res {
            assert_eq!(*k.clause(t),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));
        }
        assert!(k_simple().linear_ray(ROOT,ax).is_err());
    };
    let a = x().pow(2).add(&f(y().pow(2)));
    let b = x().mul(&f(x()));
    check(a.clone(),x().pow(2).add(&y().mul(&f(y()))),true);
    check(a.clone(),b.add(&y().pow(2)),true);
    check(a.clone(),b.scale(&q(2)).add(&y().pow(2)),false);
    check(a.clone(),b.add(&y().pow(2)).add(&x()),false);
    check(a.scale(&q(-1)),b.add(&y().pow(2)),false);
    check(x().pow(2).add(&f(y())),b.add(&f(y())),true);
    check(x().pow(2).add(&f(y())),b.add(&y().pow(2)),false);
}

#[test]
fn linear_scale_checks_both_factors() {
    let a = x().add(&f(x())).mul(&f(y()));
    let check = |arg: Poly, rhs: Poly, ok: bool| {
        let mut k = Kernel::new(f(arg),rhs).unwrap();
        let ax = k.axiom();
        let res = k.linear_scale(ROOT,ax);
        assert_eq!(res.is_ok(),ok);
        if let Ok(t) = res {
            assert_eq!(*k.clause(t),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));
        }
        assert!(k_simple().linear_scale(ROOT,ax).is_err());
    };
    check(a.clone(),x().mul(&y().add(&f(y()))),true);
    check(a.clone(),f(x()).mul(&y()),true);
    check(a.clone(),x().mul(&f(y())),true);
    check(a.clone(),c(0),false);
    check(a.clone(),f(x()).mul(&f(y())),false);
    check(a.add(&c(1)),x().mul(&y()),false);
    check(x().mul(&f(y())),f(x()).mul(&y()),false);
}

#[test]
fn affine_image_requires_full_action_and_valid_intercept() {
    let check = |arg: Poly, rhs: Poly, ok: bool| {
        let mut k = Kernel::new(f(arg),rhs).unwrap();
        let ax = k.axiom();
        let res = k.affine_image(ROOT,ax);
        assert_eq!(res.is_ok(),ok);
        if let Ok(t) = res {
            let p = f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
            assert_eq!(*k.clause(t),cl(1,vec![Lit::eq(p)]));
        }
        assert!(k_simple().affine_image(ROOT,ax).is_err());
    };
    let v = x().mul(&f(y()));
    let a = x().add(&f(x()).mul(&f(y())));
    check(a.clone(),f(x()).add(&v),true);
    check(a.clone(),x().pow(4).add(&v),true);
    check(a.clone(),x().pow(4).add(&v).add(&c(1)),false);
    check(a.clone(),f(x()).add(&x().mul(&y())),false);
    check(a.add(&y()),f(x()).add(&v),false);
    // f(t)=t-1 except f(0)=0 is a nonaffine solution.
    check(x().add(&v),f(x()).add(&v),false);
}

#[test]
fn log_map_checks_composition_constants_and_domain() {
    use fe_kernel::ArbPiece::{Free,LogMap};
    let verify = |lhs: Poly, rhs: Poly, projection: bool, bound: u8, scale: Q| {
        let k = Kernel::new(lhs,rhs).unwrap();
        let pc = LogMap {projection,bound,scale};
        assert!(k.verify_arbitrary(vec![q(0)],vec![pc.clone(),Free,Free]).is_err());
        assert!(k.verify_arbitrary(vec![q(0)],vec![pc.clone()]).is_err());
        k.verify_arbitrary(vec![],vec![pc]).is_ok()
    };
    let xy = x().mul(&y());
    let m = f(x()).mul(&f(y()));
    assert!(verify(f(m.clone()),xy.clone(),false,1,q(1)));
    assert!(!verify(f(m.clone()),xy.clone(),true,1,q(1)));
    assert!(verify(f(m.clone()),m.clone(),true,1,q(1)));
    assert!(!verify(f(m.clone()),m.clone(),false,1,q(1)));
    let lhs = f(xy.scale(&q(5)));
    assert!(verify(lhs.clone(),m.scale(&q(10)),false,5,qf(1,2)));
    assert!(!verify(lhs.clone(),m.scale(&q(10)),false,3,qf(1,2)));
    assert!(!verify(lhs,m.scale(&q(10)),false,5,q(1)));
    assert!(!verify(f(x().add(&y())),f(x()).add(&f(y())),false,7,q(1)));
    assert!(!verify(f(xy),m,false,7,q(0)));
}

fn check_affine_action(lhs:Poly, rhs:Poly, punctured:bool, ok:bool) {
    let mut k=Kernel::new(f(lhs),rhs).unwrap();
    let ax=k.axiom();
    let call=|k:&mut Kernel| if punctured { k.affine_punctured(ROOT,ax) }
                                      else { k.affine_dilation(ROOT,ax) };
    let res=call(&mut k);
    assert_eq!(res.is_ok(),ok);
    if let Ok(t)=res {
        let p=f(x()).sub(&f(c(1)).sub(&f(c(0))).mul(&x())).sub(&f(c(0)));
        assert_eq!(*k.clause(t),cl(1,vec![Lit::eq(p)]));
    }
    assert!(call(&mut k_simple()).is_err());
}

#[test]
fn dilation_checks_sign_factor_and_exception() {
    let test=|l,r,ok| check_affine_action(l,r,false,ok);
    let sq=x().pow(2);
    let sqf=f(x()).pow(2);
    let m=x().mul(&f(x()));
    let u=x().mul(&f(y()));
    let v=y().mul(&f(x()));
    let w=f(x()).mul(&f(y()));
    test(sq.add(&u),sq.add(&w),true);
    test(sqf.add(&u),sq.add(&w),true);
    test(m.add(&v),sq.add(&w),true);
    test(sq.add(&v),sqf.add(&w),true);
    // f=|x| is a genuine counterexample when the shift is not one-sided.
    test(m.add(&u),sq.add(&w),false);
    test(sq.add(&v),sqf.sub(&w),false);
    test(sqf.add(&v).add(&y()),sq.add(&w),false);
    test(sqf.add(&v),sq.add(&w).add(&x()),false);
}

#[test]
fn punctured_checks_exact_support() {
    let test=|l,r,ok| check_affine_action(l,r,true,ok);
    let sq=x().pow(2);
    let a=f(x()).pow(2);
    let m=x().mul(&f(x()));
    let t=x().mul(&y());
    let z=f(t.clone());
    test(m.add(&z),sq.add(&z),true);
    test(a.add(&t),m.add(&z),true);
    test(a.add(&t),m.add(&z).add(&x()),false);
    test(m.add(&z).add(&c(1)),sq.add(&z),false);
    // Without the image square the value at zero may be arbitrary.
    test(m.add(&t),m.add(&z),false);
    test(a.add(&z),m.add(&z),false);
}

#[test]
fn linear_tail_checks_support_and_signs() {
    let u=x().mul(&f(x()));
    let v=f(y()).pow(2);
    let test=|a:Poly,b:Poly,ok:bool| {
        let mut k=Kernel::new(f(a),b).unwrap();
        let ax=k.axiom();
        let r=k.linear_tail(ROOT,ax);
        assert_eq!(r.is_ok(),ok);
        if let Ok(h)=r {
            assert_eq!(*k.clause(h),cl(1,vec![Lit::eq(f(x()).sub(&f(c(1)).mul(&x())))]));
        }
        assert!(k_simple().linear_tail(ROOT,ax).is_err());
    };
    let rhs=f(x()).pow(2).add(&y().pow(2));
    test(u.add(&v),rhs.clone(),true);
    test(u.add(&v),f(x().pow(2)).add(&y().pow(2)),true);
    test(u.sub(&v),rhs.clone(),false);
    test(u.add(&v),rhs.add(&c(1)),false);
    // Allowing xf(x) on the right would miss bounded sign choices.
    test(u.add(&v),u.add(&y().pow(2)),false);
}

#[test]
fn cofinite_checks_free_variable() {
    let t=x().pow(2).sub(&c(1)).mul(&y()).add(&x());
    let m=x().mul(&f(x()));
    let test=|p:Poly,r:Poly,ok:bool| {
        let mut k=Kernel::new(f(m.add(&f(p))),m.add(&r)).unwrap();
        let ax=k.axiom();
        let v=k.affine_cofinite(ROOT,ax);
        assert_eq!(v.is_ok(),ok);
        if let Ok(h)=v {
            let z=f(c(0));
            assert_eq!(*k.clause(h),cl(1,vec![Lit::eq(f(x()).sub(&f(c(1)).sub(&z).mul(&x())).sub(&z))]));
        }
        assert!(k_simple().affine_cofinite(ROOT,ax).is_err());
    };
    test(t.clone(),t.scale(&q(-3)),true);
    test(t.clone(),t.add(&c(2)),false);
    test(y().pow(2),y().pow(2),false);
    test(f(y()),f(y()),false);
    test(t,c(0),false);
}

#[test]
fn algebraic_split_rejects_ambiguous_products() {
    let k=Kernel::new(f(x().pow(3)),f(x()).pow(3)).unwrap();
    assert!(k.verify_algebraic_split(x(),c(0)).unwrap().algebraic());
    assert!(k.verify_rational_split(x(),c(0)).is_err());
    assert!(k.verify_algebraic_split(x(),x()).is_err());
    assert!(k.verify_algebraic_split(y(),c(0)).is_err());
    let prod=Kernel::new(f(x().mul(&y())),f(x()).mul(&f(y()))).unwrap();
    // A transcendental and its reciprocal multiply to an algebraic number.
    assert!(prod.verify_algebraic_split(x(),c(0)).is_err());
}

#[test]
fn bounded_choice_requires_separation() {
    use fe_kernel::ArbPiece::{Choice,Fixed};
    let m=x().mul(&f(x()));
    let k=Kernel::new(f(m.add(&f(y()).pow(2))),m.add(&y().pow(2))).unwrap();
    let mut pcs=vec![Fixed(x());5];
    pcs[2]=Choice(x(),x().neg());
    assert!(k.verify_arbitrary(vec![qf(-1,4),qf(-1,8)],pcs.clone()).is_ok());
    // x=-1 with the sign flipped maps to -1 itself; not a solution.
    assert!(k.verify_arbitrary(vec![q(-2),qf(-1,2)],pcs.clone()).is_err());
    assert!(k.verify_arbitrary(vec![qf(1,8),qf(1,4)],pcs).is_err());
}

#[test]
fn signed_ray_requires_correct_branch_and_balanced_terms() {
    let u=x().pow(2);
    let v=f(x().mul(&y()));
    let w=f(x()).mul(&f(y()));
    let mut k=Kernel::new(f(u.add(&v)),u.add(&w)).unwrap();
    let ax=k.axiom();
    assert_eq!(k.signed_slope(ROOT,ax).unwrap(),q(1));
    assert!(k.signed_ray(ROOT,ax,ax).is_err());
    assert!(k_simple().signed_slope(ROOT,ax).is_err());
    let (b,h,d,hs,_)=k.split_em(ROOT,cl(0,vec![Lit::eq(f(c(-1)).add(&c(1)))])).unwrap();
    assert!(k.signed_ray(d,ax,h).is_err());
    assert!(k.signed_ray(b,ax,hs[0]).is_err());
    let line=k.signed_ray(b,ax,h).unwrap();
    assert_eq!(*k.clause(line[0]),cl(1,vec![Lit::eq(f(x()).sub(&x()))]));
    let pw=k.signed_ray(d,ax,hs[0]).unwrap();
    assert_eq!(pw.len(),3);
    assert_eq!(*k.clause(pw[1]),cl(0,vec![Lit::eq(f(c(0)))]));
    for (a,r) in [(u.sub(&v),u.add(&w)),(u.add(&w),u.add(&v.scale(&q(2)))),
                  (u.add(&v),u.add(&w).add(&c(1))),(f(x()).pow(2).add(&v),u.scale(&q(2)).add(&w))] {
        let t=Kernel::new(f(a),r).unwrap();
        assert!(t.signed_slope(ROOT,t.axiom()).is_err());
    }
}

#[test]
fn affine_transport_checks_slice_and_nonconstant_shift() {
    let r=f(x()).add(&x().mul(&f(y())));
    for (g,t,ok) in [(x(),x().mul(&y()),true),(x().pow(2),x().pow(3).mul(&y()),true),
        (c(1),x().mul(&y()),false),(x(),x().mul(&y()).scale(&q(2)),false),
        (x(),x().mul(&y().pow(2)),false),(x(),f(x()).mul(&y()),false)] {
        let mut k=Kernel::new(f(g.add(&f(t))),r.clone()).unwrap();
        let ax=k.axiom();
        let v=k.affine_transport(ROOT,ax);
        assert_eq!(v.is_ok(),ok);
        if let Ok(h)=v {
            let z=f(c(0));
            assert_eq!(*k.clause(h),cl(1,vec![Lit::eq(f(x()).sub(&f(c(1)).sub(&z).mul(&x())).sub(&z))]));
        }
        assert!(k_simple().affine_transport(ROOT,ax).is_err());
    }
}

#[test]
fn mixed_shift_checks_witness_and_parameter() {
    let m=x().mul(&f(x()));
    let eq=|p:Poly|Kernel::new(f(m.add(&p)),m.add(&f(p))).unwrap();
    let mut k=eq(x().pow(2).mul(&y()));
    let ax=k.axiom();
    assert_eq!(k.mixed_slope(ROOT,ax).unwrap(),q(1));
    assert!(k_simple().mixed_slope(ROOT,ax).is_err());
    for p in [y().pow(2),x().add(&c(1)).mul(&y()),f(y())] {
        let bad=eq(p);
        assert!(bad.mixed_slope(ROOT,bad.axiom()).is_err());
    }
    let (b,h,d,v,ids)=k.split_em(ROOT,cl(1,vec![Lit::eq(x()),Lit::eq(f(x()))])).unwrap();
    for (a,w,i) in [(b,[v[0],v[1]],ids[0]),(d,[v[0];2],ids[0]),(d,[v[0],v[1]],ids[0]+1)]{
        assert!(k.mixed_shift(a,ax,w,i).is_err());
    }
    let r=k.mixed_shift(d,ax,[v[0],v[1]],ids[0]).unwrap();
    assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&x()).sub(&f(c(0))))]));
    let pcs=vec![c(0),Poly::cnst(1000),c(0)];
    let pw=k.verify_piecewise(vec![q(0)],pcs.clone()).unwrap();
    assert!(pw.free_origin());
    assert!(k.verify_piecewise(vec![q(1)],pcs.clone()).is_err());
    assert!(k.verify_piecewise(vec![q(0)],vec![Poly::cnst(1000),c(0),c(0)]).is_err());
    assert!(Kernel::new(f(x()),c(0)).unwrap().verify_piecewise(vec![q(0)],pcs).is_err());
    assert!(k.mark_piecewise(b,vec![ax,h,h],pw.clone()).is_err());
    k.mark_piecewise(b,vec![h;3],pw).unwrap();
    k.mark_solution(d,r,k.verify_solution(&x().add(&f(c(0)))).unwrap()).unwrap();
    assert!(k.conclude().complete);
}

#[test]
fn polar_shift_checks_both_occurrences() {
    for (p,t,ok) in [(y(),y(),true),(x().mul(&y()),x().mul(&y()),true),
        (x().mul(&y()),y(),false),(y().pow(2),y().pow(2),false),(c(3),c(3),false)] {
        let mut k=Kernel::new(f(f(x()).pow(2).add(&p)),x().pow(2).add(&f(t))).unwrap();
        let ax=k.axiom();
        let got=k.polar_shift(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));}
        assert!(k_simple().polar_shift(ROOT,ax).is_err());
    }
}

#[test]
fn ray_composition_checks_balance_and_ray() {
    let t=x().mul(&f(x()));
    let w=f(x()).pow(2);
    let z=x().mul(&f(y()));
    let a=f(x().mul(&y()));
    for (u,v,ok) in [
        (t.add(&f(y().pow(4))),y().pow(4),true),
        (t.add(&f(y().pow(3))),y().pow(3),false),
        (t.add(&f(y().pow(2))),y().pow(2).scale(&q(2)),false),
        (w.add(&z),a.clone(),true),(w.sub(&z),a.clone(),false),
        (w.add(&z),a.scale(&q(2)),false),(w.add(&z),a.add(&c(1)),false)
    ]{
        let mut k=Kernel::new(f(u),x().pow(2).add(&v)).unwrap();
        let ax=k.axiom();
        let got=k.ray_composition(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));}
        assert!(k_simple().ray_composition(ROOT,ax).is_err());
    }
}

#[test]
fn square_support_checks_terms() {
    let z=f(y()).pow(2);
    let h=x().mul(&f(x())).add(&y().mul(&f(y())));
    for (a,b,ok) in [(z.clone(),h.clone(),true),(z.neg(),h.clone(),false),
        (z.clone(),h.add(&c(2)),false),(y().pow(2),h,false)]{
        let mut k=Kernel::new(f(x().pow(2).add(&a)),b).unwrap();
        let ax=k.axiom();
        let got=k.square_support(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));}
        assert!(k_simple().square_support(ROOT,ax).is_err());
    }
}

#[test]
fn graph_transpose_checks_involution_and_determinant() {
    let u=x().add(&f(x()));
    let w=u.mul(&f(y()));
    for (arg,k0,extra,ok) in [(w.clone(),1,0,true),(w.clone(),2,0,false),
        (w.clone(),1,1,false),(u.mul(&y().add(&f(y()))),1,0,false),
        (w.add(&x().pow(2)),1,0,false),(w.add(&y()).add(&c(4)),1,0,true)]{
        let rhs=arg.subst_vars(&[y(),x()]).scale(&q(k0)).add(&c(extra));
        let mut k=Kernel::new(f(arg),rhs).unwrap();
        let ax=k.axiom();
        let got=k.graph_transpose(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {
            let z=f(c(0));
            assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&f(c(1)).sub(&z).mul(&x())).sub(&z))]));
        }
        assert!(k_simple().graph_transpose(ROOT,ax).is_err());
    }
}

#[test]
fn support_action_checks_exact_shape() {
    let fx=f(x());
    let v=fx.mul(&f(y()));
    let w=f(x().pow(2).mul(&c(3)));
    let u=fx.mul(&x().add(&y()));
    for (a,b,ok) in [
        (u.clone(),w.add(&v),true),
        (u.clone(),x().mul(&fx).add(&v),true),
        // For a=1, d=2, f(-1)=1/2 and zero elsewhere solves the equation.
        (u.clone(),w.add(&v.mul(&c(2))),false),
        (u.neg(),w.add(&v),false),
        (u.clone(),w.sub(&v),false),
        (u.clone(),v.sub(&w),false),
        (u.clone(),v.add(&f(x().pow(2).neg())),false),
        (u.clone(),v.add(&f(y().pow(2))),false),
        (u.clone(),v.add(&w).add(&c(1)),false),
        (u.add(&fx.mul(&y())),v.add(&w),false),
        (u.clone(),v.clone(),false),
        (u,w,false)
    ] {
        let mut k=Kernel::new(f(a),b).unwrap();
        let ax=k.axiom();
        let got=k.support_action(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {
            let z=f(c(0));
            let eq=f(x()).sub(&x().mul(&f(c(1)).sub(&z))).sub(&z);
            assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(eq)]));
        }
        assert!(k_simple().support_action(ROOT,ax).is_err());
    }
}

#[test]
fn reciprocal_scale_requires_matched_arguments_and_weights() {
    let a=x().mul(&f(y()));
    let u=y().mul(&f(x().mul(&c(-3))));
    let v=f(x().mul(&y()).mul(&c(-3)));
    for (l,r,ok) in [
        (a.clone(),u.add(&v).mul(&c(-2)),true),
        (a.clone(),u.sub(&v),false),
        (a.clone(),u.add(&f(x().mul(&y()))),false),
        (a.clone(),u.add(&v).add(&x()),false),
        (a.add(&x()),u.add(&v),false),
        (a,v,false)
    ] {
        let mut k=Kernel::new(f(l),r).unwrap();
        let ax=k.axiom();
        let got=k.reciprocal_scale(ROOT,ax);
        assert_eq!(got.is_ok(),ok);
        if let Ok(r)=got {assert_eq!(*k.clause(r),cl(1,vec![Lit::eq(f(x()).sub(&x().mul(&f(c(1)))))]));}
        assert!(k_simple().reciprocal_scale(ROOT,ax).is_err());
    }
}

#[test]
fn range_upper_accepts_odd_slice_rejects_singular_and_unbalanced() {
    let v=x().mul(&y().pow(3)).add(&x().pow(2));
    let upper=|p:Poly,n:u32,a:i64,b:i64|Kernel::new(
        f(f(p.clone()).scale(&qf(1,2)).add(&f(x()).pow(n).scale(&q(a)))),
        f(p).add(&x().pow(n).scale(&q(b)))).unwrap();
    let mut k=upper(v.clone(),4,3,96);
    assert_eq!(k.classify_range().unwrap(),"upper_ray");
    assert!(k.conclude().complete);
    assert!(matches!(k.range_form(),Some(fe_kernel::RangeForm::UpperRay{scale,power:4,..}) if *scale==q(2)));
    for mut bad in [
        upper(v.clone(),4,3,95),
        upper(v.clone(),3,3,48),
        upper(v,4,-3,-96),
        upper(y().pow(2),4,3,96),
        upper(y().mul(&x().sub(&c(2))),4,3,96),
        upper(f(y()),4,3,96),
        upper(x(),4,3,96)
    ] {
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
    // A theorem containing nonpolynomial branches must never be imported
    // as the disjunction of the displayed polynomial subfamilies.
    let (l,r)=k.equation();
    let mut outer=Kernel::new(l.clone(),r.clone()).unwrap();
    assert!(outer.import_lemma(ROOT,outer.axiom(),std::rc::Rc::new(k)).is_err());
}

#[test]
fn range_multiplier_checks_independence_and_offsets() {
    let p=x().pow(3).add(&c(2));
    let v=p.mul(&f(y()));
    let l=f(p.add(&v.scale(&q(3))));
    let r=f(p.clone()).sub(&v.scale(&q(5)));
    let mut k=Kernel::new(l.clone(),r.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"multiplier_group");
    assert_eq!(k.conclude().families.len(),2);
    for (left,right) in [(l.clone(),r.add(&c(1))),(l,f(p.clone())),
        (f(x().add(&x().mul(&f(x())))),f(x()).add(&x().mul(&f(x())))),
        (f(x().add(&x().mul(&f(y().pow(2))))),f(x()).add(&x().mul(&f(y().pow(2)))))] {
        assert!(Kernel::new(left,right).unwrap().classify_range().is_err());
    }
}

#[test]
fn range_retraction_checks_full_product_and_outer_coefficients(){
    let p=y().sub(&c(1));
    let t=x().pow(3).sub(&x());
    let v=p.mul(&f(t.clone()));
    let l=f(f(p.clone()).add(&v).scale(&q(-2)));
    let r=f(p.clone()).add(&f(p.mul(&t)));
    let mut k=Kernel::new(r.clone(),l.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"image_retraction");
    assert_eq!(k.conclude().families.len(),2);
    for (left,right) in [(l.clone(),r.add(&x())),(l,f(p.clone()).add(&f(t))),
        (f(f(p).add(&v.scale(&q(-2)))),r)] {
        assert!(Kernel::new(left,right).unwrap().classify_range().is_err());
    }
}

#[test]
fn product_character_requires_both_terms_and_complete_real_roots() {
    let u=y().add(&c(4));
    let v=x().pow(3);
    let z=u.mul(&v);
    let p=f(u.clone()).mul(&f(v.clone()));
    let l=f(p.sub(&f(z.clone()).scale(&q(6))));
    let r=z.scale(&q(6)).sub(&f(z.clone()).scale(&q(11)));
    let mut k=Kernel::new(r.clone(),l.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"product_character");
    assert_eq!(k.conclude().families.len(),3);
    // Missing term, extraneous term, wrong product; (s-1)(s²-2) is not split over Q.
    for (a,b) in [(l.clone(),z.clone()),(l.clone(),f(z.clone())),(l,r.add(&x())),
        (f(p.clone().sub(&f(z.clone()))),f(z.clone()).scale(&q(2)).sub(&z.scale(&q(2)))),
        (f(p),x().add(&f(z)))] {
        assert!(Kernel::new(a,b).unwrap().classify_range().is_err());
    }
}

#[test]
fn product_orbit_requires_odd_surjection_and_odd_difference() {
    let eq=|p:u32,r:u32,v:Poly,d:i64| {
        let a=x().pow(p).mul(&f(x())).scale(&q(2));
        let b=x().pow(r).mul(&f(x())).mul(&f(v.clone())).scale(&q(3));
        let l=f(a.add(&b));
        let h=f(x().pow(p+1).scale(&q(4)));
        let k=f(x().pow(r+1).mul(&v).scale(&q(d)));
        Kernel::new(l,h.add(&k)).unwrap()
    };
    for (d,n) in [(12,2),(6,1)] {
        let mut k=eq(5,2,y().pow(3).add(&c(1)),d);
        assert_eq!(k.classify_range().unwrap(),"product_orbit");
        assert_eq!(k.conclude().families.len(),n);
    }
    for mut k in [eq(4,2,y(),6),eq(5,1,y(),6),eq(3,2,y().pow(2),6),
        eq(3,2,x(),6),eq(3,2,y(),0)] {
        assert!(k.classify_range().is_err());
    }
}

#[test]
fn slice_pair_checks_both_slices_and_the_unsliced_equation() {
    let l = f(x().scale(&q(6)).add(&f(x()).scale(&q(3))).mul(&f(y())));
    let rhs = |d, e| y().mul(&f(x())).scale(&q(d)).add(&f(x().mul(&y())).scale(&q(e)));
    let r = rhs(12, 12);
    let mut k = Kernel::new(l.clone(), r.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(), "slice_pair");
    assert_eq!(k.conclude().families.len(), 3);
    // Wrong d, k=0, irrational roots, one altered slice, both slices
    // intact but spurious candidate lines fail on the full equation.
    for bad in [rhs(11, 13), rhs(12, -12), rhs(12, 1),
        r.add(&y().sub(&c(1))), r.add(&x().sub(&c(1)).mul(&y().sub(&c(1))))] {
        let mut k = Kernel::new(l.clone(), bad).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
    // Strictly negative discriminant: zero only.
    let mut k = Kernel::new(l, rhs(12, -20)).unwrap();
    assert_eq!(k.classify_range().unwrap(), "slice_pair");
    assert_eq!(k.conclude().families.len(), 1);
}

#[test]
fn square_shift_checks_independence_surjectivity_and_all_terms() {
    let make = |p: Poly, u: Poly| {
        (f(p.add(&f(u.pow(2).scale(&q(-2))).scale(&q(3)))),
         f(p).add(&u.mul(&f(u.clone())).scale(&q(5))))
    };
    let (l,r) = make(x(), y());
    let mut kernel = Kernel::new(l.clone(), r.clone()).unwrap();
    assert_eq!(kernel.classify_range().unwrap(), "square_shift");
    let sol = kernel.conclude();
    assert!(sol.complete);
    assert_eq!(sol.families.len(), 2);
    assert!(sol.families.iter().any(|g| g.g() == &x().scale(&qf(-5,6))));
    for (lhs,rhs) in [
        make(x().pow(2),y()), make(x(),y().pow(2)), make(x(),x()),
        make(x().add(&y()),y()), (l.clone(),r.add(&c(1))),
        (l.clone(),f(x())), (l, f(x()).add(&x().mul(&f(y())))),
    ] {
        let mut k=Kernel::new(lhs,rhs).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
}

#[test]
fn even_shift_checks() {
    let make = |p: Poly, u: Poly, n: u32, b: i64| {
        (f(p.add(&f(u.clone()).pow(n).scale(&q(-2)))),
         f(p).add(&f(u.pow(n).scale(&q(-1))).scale(&q(b))))
    };
    let (l,r) = make(x(), y(),4,32);
    let mut kernel = Kernel::new(l.clone(), r.clone()).unwrap();
    assert_eq!(kernel.classify_range().unwrap(), "even_shift");
    let sol = kernel.conclude();
    assert!(sol.complete);
    assert_eq!(sol.families.len(), 3);
    for s in [-2,0,2] {
        assert!(sol.families.iter().any(|g| g.g() == &x().scale(&q(s))));
    }
    let (l0,r0) = make(x(),y(),6,-2);
    let mut zero = Kernel::new(l0,r0).unwrap();
    assert_eq!(zero.classify_range().unwrap(), "even_shift");
    assert_eq!(zero.conclude().families.len(),1);
    for (lhs,rhs) in [
        make(x().pow(2),y(),4,32), make(x(),y().pow(2),4,32),
        make(x(),x(),4,32), make(x().add(&y()),y(),4,32),
        make(x(),y(),3,16), make(x(),y(),4,4),
        (l.clone(),r.add(&c(1))), (l.clone(),f(x())),
        (l.clone(), f(x()).add(&f(y().pow(2)))),
        (l, f(x()).add(&f(y().pow(4).add(&c(1))))),
    ] {
        let mut k=Kernel::new(lhs,rhs).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
}

#[test]
fn ray_quotient_checks() {
    let make = |p: Poly, u: Poly, n: u32, h: i64, a: i64, k: i64, b: i64| {
        (f(p.pow(n).scale(&q(h)).add(&f(u.pow(n).scale(&q(k))).scale(&q(a)))),
         p.pow(n-1).mul(&f(p.clone())).scale(&q(h)).add(&f(u).pow(n).scale(&q(b))))
    };
    let (l,r)=make(y(),x(),4,3,2,-6,-3);
    let mut kernel=Kernel::new(l.clone(),r.clone()).unwrap();
    assert_eq!(kernel.classify_range().unwrap(),"ray_quotient");
    let sol=kernel.conclude();
    assert!(sol.complete);
    assert_eq!(sol.families.len(),3);
    for m in [-2,0,2] {
        assert!(sol.families.iter().any(|g|g.g()==&x().scale(&q(m))));
    }
    for (lhs,rhs) in [
        make(x(),y(),3,3,2,-6,-3), make(x(),x(),4,3,2,-6,-3),
        make(x().pow(2),y(),4,3,2,-6,-3), make(x(),y().pow(2),4,3,2,-6,-3),
        make(x(),y(),4,-3,2,-6,-3), make(x(),y(),4,3,2,-6,-6),
        make(x(),y(),4,3,2,0,-3), make(x().add(&y()),y(),4,3,2,-6,-3),
        (l.clone(),r.add(&c(1))), (l.clone(),r.add(&y().pow(3).mul(&f(y())))),
        (l.add(&f(y())),r.clone()),
    ] {
        let mut k=Kernel::new(lhs,rhs).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
}

#[test]
fn image_pivot_checks() {
    let u=f(x());
    let v=f(y());
    let z=x().mul(&y());
    let lhs=u.mul(&u.add(&v)).scale(&q(3));
    let rhs=x().mul(&u).scale(&q(12)).add(&f(z.scale(&q(12))));
    let delta=x().mul(&y()).mul(&x().scale(&q(12)).pow(2).sub(&c(1)))
        .mul(&y().scale(&q(12)).sub(&c(1)));
    let e=delta.mul(&u);
    for (a,b,slopes) in [
        (lhs.clone(),rhs.clone(),vec![0,-2,2]),
        (lhs.add(&e),rhs.add(&e.scale(&q(2))),vec![0,2]),
        (lhs.clone(),rhs.add(&e),vec![0]),
        (lhs.neg(),rhs.clone(),vec![0]),
    ] {
        let mut k=Kernel::new(f(a),b).unwrap();
        assert_eq!(k.classify_range().unwrap(),"image_pivot");
        let sol=k.conclude();
        assert!(sol.complete);
        assert_eq!(sol.families.len(),slopes.len());
        for m in slopes {
            assert!(sol.families.iter().any(|g|g.g()==&x().scale(&q(m))));
        }
    }
    for (a,b) in [
        (lhs.clone(),rhs.add(&delta)), // missing f(x) factor
        (lhs.clone(),rhs.add(&e.mul(&f(z.clone())))), // unsupported atom
        (lhs.clone(),rhs.add(&u.mul(&z))), // fails pivot
        (lhs.add(&u.pow(2)),rhs.clone()),
        (lhs.clone(),rhs.add(&f(z))),
        (lhs.scale(&qf(2,3)),rhs.clone()), // irrational slope
        (lhs.clone(),rhs.add(&x().mul(&u))),
        (lhs.clone(),rhs.sub(&v)),
    ] {
        let mut k=Kernel::new(f(a),b).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
}

#[test]
fn square_commute_checks() {
    let make = |p:Poly,s:Poly,b:i64,cross:i64,h:i64,k:i64|{
        let fp=f(p.clone());
        (f(p.mul(&fp).scale(&q(b)).add(&fp.mul(&f(s.clone())).scale(&q(cross)))),
         fp.pow(2).scale(&q(h)).add(&f(p.mul(&s).scale(&q(k)))))
    };
    for (h,n) in [(-6,3),(-9,1)] {
        let (l,r)=make(y().add(&c(7)),x().pow(3),-6,3,h,12);
        let mut kernel=Kernel::new(l,r).unwrap();
        assert_eq!(kernel.classify_range().unwrap(),"square_commute");
        let sol=kernel.conclude();
        assert!(sol.complete);
        assert_eq!(sol.families.len(),n);
        if n==3 {
            for m in [-2,0,2] {
                assert!(sol.families.iter().any(|g|g.g()==&x().scale(&q(m))));
            }
        }
    }
    let (l,r)=make(x(),y(),6,3,6,12);
    for (a,b) in [
        make(x(),y(),6,3,5,12), make(x(),y(),6,3,6,11),
        make(x(),y(),6,4,6,12), make(x(),y(),6,3,-6,12),
        make(x(),x(),6,3,6,12), make(x().pow(2),y(),6,3,6,12),
        make(x(),y().pow(2),6,3,6,12),make(x(),x().add(&y()),6,3,6,12),
        (l.add(&x()),r.clone()), (l,r.add(&c(1))),
    ] {
        let mut kernel=Kernel::new(a,b).unwrap();
        assert!(kernel.classify_range().is_err());
        assert!(kernel.range_form().is_none());
    }
}

#[test]
fn reciprocal_checks() {
    let pair = |x: Poly,y: Poly,k:i64,a:i64,b:i64| {
        let gx=f(x.clone()).add(&c(3));
        let gy=f(y.clone()).add(&c(3));
        (f(c(5).add(&gx.mul(&gy).scale(&q(k)))).add(&c(3)),
        x.sub(&c(5)).mul(&gy).scale(&q(a)).add(&y.sub(&c(5)).mul(&gx).scale(&q(b))))
    };
    for (k,a,b,n) in [(2,4,4,3),(-2,4,4,1),(3,7,5,3),(7,-4,4,1)] {
        let (l,r)=pair(y().pow(3),x().add(&c(1)),k,a,b);
        let mut kernel=Kernel::new(l,r).unwrap();
        assert_eq!(kernel.classify_range().unwrap(),"reciprocal");
        let sol=kernel.conclude();
        assert!(sol.complete);
        assert_eq!(sol.families.len(),n);
        if n==3 {
            for m in [-2,0,2] {
                let g=x().sub(&c(5)).scale(&q(m)).sub(&c(3));
                assert!(sol.families.iter().any(|family|family.g()==&g));
            }
        }
    }
    let (l,r)=pair(x(),y(),2,4,4);
    for (left,right) in [
        pair(x().pow(2),y(),2,4,4),pair(x(),y().pow(2),2,4,4),
        pair(x(),x().pow(3),2,4,4),pair(x().add(&y()),y(),2,4,4),
        pair(x(),y(),3,4,4),pair(x(),y(),2,0,8),
        (l.add(&x()),r.clone()),(l.clone(),r.add(&f(x()))),(l,r.add(&c(1))),
    ] {
        let mut kernel=Kernel::new(left,right).unwrap();
        assert!(kernel.classify_range().is_err());
        assert!(kernel.range_form().is_none());
    }
}

#[test]
fn graph_pair_checks() {
    fn pair(x:Poly,y:Poly,a:i64,b:i64,k:i64,d:i64)->(Poly,Poly) {
        let p=f(x.clone()).add(&c(7));
        let r=f(y.clone()).add(&c(7));
        let s=x.sub(&c(3));
        let t=y.sub(&c(3));
        let arg=s.mul(&r).scale(&q(a)).add(&t.mul(&p).scale(&q(b))).add(&c(3));
        (f(arg).add(&c(7)),s.mul(&t).scale(&q(k)).add(&p.mul(&r).scale(&q(d))))
    }
    for (a,b,k,d,n) in [(2,5,28,0,2),(2,-2,8,0,0),(2,-2,-12,3,2),(3,3,7,6,0),(3,3,-9,1,0)] {
        let (l,r)=pair(x().pow(3).add(&x()),y().add(&c(5)),a,b,k,d);
        let mut kernel=Kernel::new(r.scale(&q(-3)),l.scale(&q(-3))).unwrap();
        assert_eq!(kernel.classify_range().unwrap(),"graph_pair");
        let sol=kernel.conclude();
        assert!(sol.complete);
        assert_eq!(sol.families.len(),n);
        if n==2 {
            for m in [-2,2] {
                let g=x().sub(&c(3)).scale(&q(m)).sub(&c(7));
                assert!(sol.families.iter().any(|family|family.g()==&g));
            }
        }
    }
    let (l,r)=pair(x(),y(),2,5,28,0);
    for (left,right) in [
        pair(x().pow(2),y(),2,5,28,0),pair(x(),y().pow(2),2,5,28,0),
        pair(x(),x().pow(3),2,5,28,0),pair(x().add(&y()),y(),2,5,28,0),
        pair(x(),y(),2,5,24,1),pair(x(),y(),2,2,8,2),pair(x(),y(),2,-2,8,-2),
        pair(x(),y(),2,5,14,0),pair(x(),y(),2,5,0,0),
        (l.add(&x()),r.clone()),(l.clone(),r.add(&f(x()))),(l,r.add(&c(1))),
    ] {
        let mut kernel=Kernel::new(left,right).unwrap();
        assert!(kernel.classify_range().is_err());
        assert!(kernel.range_form().is_none());
    }
}

#[test]
fn image_group_range_and_guards() {
    let x=x(); let y=y();
    let fx=f(x.clone());
    let xy=f(x.mul(&y));
    let rhs=x.mul(&fx.add(&f(y.clone())));
    let lhs=f(fx.pow(2).add(&xy));
    let mut k=Kernel::new(lhs.clone(),rhs.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"image_group");
    let s=k.conclude();
    assert!(s.complete);
    assert_eq!(s.families.len(),3);
    for g in [c(0),x.clone(),x.sub(&c(2))] {
        assert!(s.families.iter().any(|r|r.g()==&g));
    }
    // A fourth power, swapped variables, sign change and cubic parameter.
    let t=x.pow(3).sub(&x);
    let l=f(y.pow(4).add(&f(y.mul(&t)).scale(&q(-3))));
    let r=y.pow(4).scale(&q(-2)).add(&y.mul(&f(t)).scale(&q(6)));
    let mut k=Kernel::new(r,l).unwrap();
    assert_eq!(k.classify_range().unwrap(),"image_group");
    assert_eq!(k.conclude().families.len(),1);
    for (l,r) in [
        (f(xy.add(&y)),rhs.clone()),
        (lhs.clone(),x.pow(2).mul(&f(y.clone())).add(&x.mul(&fx))),
        (f(fx.pow(2).add(&f(x.mul(&y.pow(2))))),x.mul(&fx.add(&f(y.pow(2))))),
        (lhs.clone(),rhs.add(&c(1))),
        (lhs.clone(),x.mul(&f(y.clone())).add(&fx.pow(3))),
        (lhs,x.mul(&f(y)).add(&f(x.pow(3)))),
    ] {
        let mut k=Kernel::new(l,r).unwrap();
        assert!(k.classify_range().is_err());
        assert!(k.range_form().is_none());
    }
}

#[test]
fn ray_difference_slices_and_guards() {
    let t=x().mul(&y().pow(3)).add(&y());
    let a=x().pow(2).scale(&q(3));
    let g=x().mul(&f(x())).scale(&q(3));
    let l=f(a.add(&f(t.clone()).scale(&q(2))));
    let r=g.sub(&f(t.clone()).scale(&q(5)));
    let mut k=Kernel::new(r.clone(),l.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"ray_difference");
    let out=k.conclude();
    assert!(out.complete && out.families.len()==2);
    assert!(out.families.iter().any(|fam|fam.g()==&x().scale(&qf(-5,2))));
    let bad=x().mul(&y()).add(&c(1));
    let even=y().pow(2).add(&c(1));
    for (left,right) in [
        (l.clone(),r.add(&c(1))),
        (l,r.add(&x().mul(&f(x())))),
        (f(a.add(&bad.mul(&f(bad.clone())))),g.add(&bad.mul(&f(bad.clone())))),
        (f(a.add(&f(even.clone()))),g.add(&f(even))),
        (f(a.add(&f(t.clone()))),g.add(&f(t.add(&c(1))))),
    ] {
        let mut k=Kernel::new(left,right).unwrap();
        assert!(k.classify_range().is_err());
        assert!(!k.conclude().complete);
    }
}

#[test]
fn pencil_and_inverse_guards() {
    let t=y().pow(3).sub(&y());
    let w=x().add(&f(x()));
    let u=x().pow(2);
    let v=x().mul(&f(x()));
    let l=f(u.add(&w.mul(&f(t.clone()))));
    let r=v.add(&x().mul(&f(t.clone())).scale(&q(6)));
    let mut k=Kernel::new(r.clone(),l.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"image_pencil");
    assert!(k.conclude().complete);
    assert_eq!(k.conclude().families.len(),3);
    for m in [0,2,-3] {
        assert!(k.conclude().families.iter().any(|s|s.g()==&x().scale(&q(m))));
    }
    let p=x().mul(&t);
    let a=v.sub(&x().scale(&q(4)));
    let b=u.scale(&q(9));
    let mut k=Kernel::new(f(a.add(&p)),b.add(&f(p.clone()))).unwrap();
    assert_eq!(k.classify_range().unwrap(),"polarized");
    assert_eq!(k.conclude().families.len(),2);
    for m in [3,-3] {
        assert!(k.conclude().families.iter().any(|s|s.g()==&x().scale(&q(m)).add(&c(4))));
    }
    let mut k=Kernel::new(f(a.add(&p)),f(p.clone()).sub(&b)).unwrap();
    assert_eq!(k.classify_range().unwrap(),"polarized");
    assert!(k.conclude().complete && k.conclude().families.is_empty());
    for (lhs,rhs) in [
        (l.clone(),r.add(&y())),
        (f(u.add(&w.mul(&f(y().pow(2))))),v.add(&x().mul(&f(y().pow(2))).scale(&q(6)))),
        (f(u.add(&w.mul(&f(t.add(&c(1)))))),r.clone()),
        (l,v.add(&x().mul(&f(t)).scale(&q(3)))),
        (f(a.add(&p)),b.add(&f(p.add(&c(1))))),
        (f(a.add(&p.pow(2))),b.add(&f(p.pow(2)))),
        (f(a.add(&p)),u.scale(&q(2)).add(&f(p.clone()))),
        (f(a.add(&p)),b.add(&f(p).scale(&q(2)))),
    ] {
        let mut k=Kernel::new(lhs,rhs).unwrap();
        assert!(k.classify_range().is_err());
        assert!(!k.conclude().complete);
    }
}

#[test]
fn field_map_retraction_and_homogeneous_residual_guards() {
    use fe_kernel::ArbPiece::{FieldMap, Free};
    let xy=x().mul(&y());
    let product=f(x()).mul(&f(y()));
    let check=|l:Poly,r:Poly,residual:bool,scale:Q| {
        let k=Kernel::new(l,r).unwrap();
        let p=FieldMap{scale,residual};
        assert!(k.verify_arbitrary(vec![q(0)],vec![p.clone(),Free,Free]).is_err());
        assert!(k.verify_arbitrary(vec![q(0)],vec![p.clone()]).is_err());
        k.verify_arbitrary(vec![],vec![p]).is_ok()
    };
    let u=f(xy.clone()).scale(&q(-3)).add(&f(x()).pow(2));
    let v=product.scale(&q(-3)).add(&f(x()).pow(2));
    assert!(check(f(u.clone()),v.clone(),false,q(1)));
    assert!(!check(f(u.clone()),v.clone(),false,q(0)));
    assert!(!check(f(u.clone()),v.add(&x()),false,q(1)));
    assert!(!check(f(u),v,true,q(1)));
    // Multiplicativity does not permit distributing over a sum of raw inputs.
    assert!(!check(f(x().add(&y())),f(x()).add(&f(y())),false,q(1)));
    assert!(check(f(x().mul(&f(y()).add(&c(2)))),product.add(&f(x()).scale(&q(2))),false,q(1)));
    let arg=xy.scale(&q(3)).add(&product);
    assert!(check(f(arg.clone()),product.scale(&q(2)),true,qf(1,2)));
    assert!(!check(f(arg.clone()),product.scale(&q(2)),true,q(1)));
    assert!(!check(f(arg),product.scale(&q(2)),false,qf(1,2)));
    assert!(check(f(xy.neg().sub(&product)),product.neg(),true,q(1)));
    // Opposite signs can cancel, even when the exponents agree.
    assert!(!check(f(xy.sub(&product)),product.clone(),true,q(1)));
    assert!(!check(f(xy.add(&f(x()))),product,true,q(1)));
}

#[test]
fn log_cone_only_verified_colours_and_slopes() {
    use fe_kernel::ArbPiece::{Free, LogCone};
    let xy = x().mul(&y());
    let a = x().mul(&f(y())).add(&y().mul(&f(x())));
    let b = xy.add(&f(x()).mul(&f(y())));
    let k = Kernel::new(f(a.clone()), b.clone()).unwrap();
    let cone = LogCone([1,-1,1,-1]);
    assert!(k.verify_arbitrary(vec![], vec![cone.clone()]).is_ok());
    for wrong in [[1,1,1,1],[1,-2,1,-2],[1,-1,1,1]] {
        assert!(k.verify_arbitrary(vec![], vec![LogCone(wrong)]).is_err());
    }
    assert!(k.verify_arbitrary(vec![q(0)], vec![cone.clone()]).is_err());
    assert!(k.verify_arbitrary(vec![q(0)], vec![Free,cone.clone(),Free]).is_err());
    // This false identity would pass if the colour of a mixed product
    // were always assumed to equal the first factor's.
    for (l,r) in [(f(xy),x().mul(&f(y()))),(f(a),b.add(&x())),
        (f(x().add(&y())),f(x()).add(&f(y()))),
        (f(x().pow(3).mul(&y())),x().pow(2).mul(&f(x().mul(&y()))))] {
        assert!(Kernel::new(l,r).unwrap().verify_arbitrary(vec![],vec![cone.clone()]).is_err());
    }
}

#[test]
fn valuation_checks_ties_intercepts_and_domain() {
    use fe_kernel::ArbPiece::{Free, Valuation};
    // Remove the small part: f is the identity outside the valuation ring
    // plus one, and the identity inside. The second summand cannot change
    // the weight of the factor 4y if y is outside the ring.
    let xy=x().mul(&y());
    let shifted=Valuation([(1,1),(1,0),(1,0)]);
    let relation=|a:i64| {
        let delta=x().mul(&f(y()).sub(&y()));
        Kernel::new(f(xy.scale(&q(a)).add(&delta)),f(xy.clone()).add(&delta).add(&xy.scale(&q(a-1)))).unwrap()
    };
    let k=relation(4);
    assert!(k.verify_arbitrary(vec![],vec![shifted.clone()]).is_ok());
    assert!(k.verify_arbitrary(vec![q(0)],vec![shifted.clone()]).is_err());
    assert!(k.verify_arbitrary(vec![q(0)],vec![Free,shifted.clone(),Free]).is_err());
    assert!(k.verify_arbitrary(vec![],vec![Valuation([(1,0);3])]).is_err());
    assert!(relation(0).verify_arbitrary(vec![],vec![shifted.clone()]).is_err());
    // x and y can have equal negative weight but x+y can be a unit or zero.
    let k=Kernel::new(f(x().add(&y())),f(x()).add(&y())).unwrap();
    assert!(k.verify_arbitrary(vec![],vec![shifted.clone()]).is_err());
    // Never treat zero as a unit; a nonzero last intercept is visible at 0.
    let k=Kernel::new(f(c(0)),c(0)).unwrap();
    assert!(k.verify_arbitrary(vec![],vec![Valuation([(1,0),(1,0),(1,1)])]).is_err());
    assert!(k.verify_arbitrary(vec![],vec![shifted]).is_ok());
}

#[test]
fn field_lift_checks_center_trend_and_domain() {
    let x = || Poly::var(0).sub(&c(1));
    let y = || Poly::var(1).sub(&c(1));
    use fe_kernel::ArbPiece::{FieldLift, Free};
    // G(x)=f(x+1)-2(x+1)+1. Test multiplicativity with a negative
    // multiplier to distinguish G(-3)=-3 from G(-3)=-1.
    let g = |u: Poly| {
        let z = u.add(&c(1));
        f(z.clone()).sub(&z.scale(&q(2))).add(&c(1))
    };
    for (residual, factor) in [(false, -3), (true, -1)] {
        let piece = FieldLift { m: 2, h: -1, c: 1, s: 1, residual };
        let k = Kernel::new(g(x().mul(&y()).scale(&q(-3))),g(x()).mul(&g(y())).scale(&q(factor))).unwrap();
        assert!(k.verify_arbitrary(vec![], vec![piece.clone()]).is_ok());
        for bad in [
            FieldLift { m: 2, h: -1, c: 1, s: 0, residual },
            FieldLift { m: 2, h: -1, c: 1, s: 1, residual: !residual },
            FieldLift { m: 2, h: -1, c: 0, s: 1, residual },
            FieldLift { m: 2, h: 0, c: 1, s: 1, residual },
        ] {
            assert!(k.verify_arbitrary(vec![], vec![bad]).is_err());
        }
        assert!(k.verify_arbitrary(vec![q(0)], vec![piece.clone()]).is_err());
        assert!(k.verify_arbitrary(vec![q(0)], vec![Free,piece.clone(),Free]).is_err());
        let nonadd = Kernel::new(g(x().add(&y())),g(x()).add(&g(y()))).unwrap();
        assert!(nonadd.verify_arbitrary(vec![], vec![piece]).is_err());
    }
}

#[test]
fn signed_layer_signs_boundaries_and_rejects() {
    use fe_kernel::ArbPiece::{SignedLayer, Free};
    let witness=SignedLayer([[2,-2,1],[-2,2,1],[2,-2,1]]);
    // |x| and |-x| agree, but the same equality does not hold for odd rows.
    let even=Kernel::new(f(x()),f(x().neg())).unwrap();
    assert!(even.verify_arbitrary(vec![],vec![witness.clone()]).is_ok());
    assert!(even.verify_arbitrary(vec![],vec![SignedLayer([[2,2,1],[-2,2,1],[2,-2,1]])]).is_err());
    assert!(even.verify_arbitrary(vec![],vec![SignedLayer([[2,-2,1];3])]).is_err());
    assert!(even.verify_arbitrary(vec![q(0)],vec![witness.clone(),Free,Free]).is_err());
    let k=Kernel::new(f(x().scale(&q(-3))),f(x()).scale(&q(3)).sub(&c(2))).unwrap();
    assert!(k.verify_arbitrary(vec![],vec![witness.clone()]).is_ok());
    let wrong=Kernel::new(f(x().scale(&q(-3))),f(x()).scale(&q(3))).unwrap();
    assert!(wrong.verify_arbitrary(vec![],vec![witness.clone()]).is_err());
    // v(x)=v(y)=0 does not imply v(x+y)=0; cancellation can cross a layer.
    let sum=x().add(&y());
    let add=Kernel::new(f(sum),f(x()).add(&f(y()))).unwrap();
    assert!(add.verify_arbitrary(vec![],vec![SignedLayer([[1,1,0],[1,1,0],[0,0,0]])]).is_err());
    let boundary=Kernel::new(f(x().pow(3)),f(x().pow(3).neg())).unwrap();
    assert!(boundary.verify_arbitrary(vec![],vec![witness]).is_err());
}

#[test]
fn fibers_require_odd_dilation_and_exact_separation() {
    let lhs = |p| f(x().pow(p).mul(&x().scale(&q(2)).sub(&f(y()).scale(&q(3)))));
    let prod = |p| f(x().pow(p).mul(&y()).scale(&q(2)));
    let v = |p| x().pow(p).mul(&f(x())).scale(&q(2));
    let mut k = Kernel::new(lhs(3), v(3).add(&prod(3))).unwrap();
    assert_eq!(k.classify_range().unwrap(), "fibers");
    assert!(k.conclude().complete);
    assert_eq!(k.conclude().families.len(), 2);
    for (l, r) in [
        (lhs(2), v(2).add(&prod(2))),
        (lhs(3), v(3).add(&prod(3).scale(&q(2)))),
        (lhs(3), v(3).add(&prod(1))),
        (lhs(3), f(y()).add(&prod(3))),
        (lhs(3), v(3).add(&prod(3)).add(&c(1))),
    ] {
        let mut bad = Kernel::new(l, r).unwrap();
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
}

#[test]
fn mirror_requires_exact_product_and_parity() {
    use fe_kernel::RangeForm;
    let lhs = |n| f(x().pow(n).scale(&q(3)).add(&f(x()).mul(&f(y())).scale(&q(2))));
    let v = x().pow(4).scale(&q(6));
    let term = |d| f(x().mul(&y()).scale(&q(d)));
    for (d, roots, even) in [
        (8, vec![q(2)], Some(q(2))),
        (-8, vec![], Some(q(2))),
    ] {
        let mut k = Kernel::new(lhs(4), v.add(&term(d))).unwrap();
        assert_eq!(k.classify_range().unwrap(), "mirror");
        assert!(matches!(k.range_form(), Some(RangeForm::Mirror{roots:r,abs:t,..}) if r==&roots && t==&even));
        assert!(k.conclude().complete);
    }
    for (l,r) in [
        (lhs(3), v.add(&term(8))),
        (lhs(4), v.add(&term(8).scale(&q(2)))),
        (lhs(4), v.add(&term(8)).add(&c(1))),
        (lhs(4), v.add(&term(6))), // irrational magnitude not certified
        (lhs(4), x().pow(3).add(&term(8))),
        (lhs(4), v.add(&f(x().mul(&y().pow(2))))),
    ] {
        let mut k = Kernel::new(l,r).unwrap();
        assert!(k.classify_range().is_err());
        assert!(!k.conclude().complete);
    }
}

#[test]
fn shift_polar_requires_full_slices_and_origin() {
    use fe_kernel::RangeForm;
    let t = x().pow(2).mul(&y().pow(3)).add(&y().scale(&q(2)));
    let u = f(x().pow(2)).scale(&q(-3));
    let v = x().mul(&f(x()));
    let pair = |p: Poly| (f(p.add(&u)), f(p).add(&v));
    let (l,r) = pair(t.clone());
    let mut k = Kernel::new(l.clone(),r.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(), "shift_polar");
    assert!(matches!(k.range_form(), Some(RangeForm::ShiftPolar{roots,..})
        if *roots == vec![q(0),qf(-1,3)]));
    assert!(k.conclude().complete);
    for (a,b) in [
        pair(x().mul(&y().pow(2))),
        pair(x().mul(&y()).add(&c(1))),
        pair(x().sub(&c(1)).mul(&y())),
        (l.clone(),r.add(&c(1))),
        (l,f(t.clone()).add(&v.scale(&q(2)))),
        (f(t.add(&f(x().pow(3)))),r),
    ] {
        let mut bad=Kernel::new(a,b).unwrap();
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
}

#[test]
fn shift_polar_reverse_requires_same_base_and_square() {
    use fe_kernel::RangeForm;
    let t = y().mul(&x().pow(3)).add(&c(1));
    let u = y().mul(&f(y())).scale(&q(5));
    let v = f(y().pow(2));
    let pair = |p: Poly| (f(p.add(&u)), f(p).add(&v));
    let (l,r) = pair(t.clone());
    let mut k = Kernel::new(l.clone(),r.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(), "shift_polar");
    assert!(matches!(k.range_form(), Some(RangeForm::ShiftPolar{reverse:true,roots,..})
        if *roots == vec![q(0),qf(1,5)]));
    assert!(k.conclude().complete);
    for (a,b) in [
        pair(x().pow(2).mul(&y())),
        pair(y().add(&c(1)).mul(&x())),
        (l.clone(),r.add(&c(1))),
        (l.clone(),f(t.clone()).add(&f(y().pow(3)))),
        (l,f(t.add(&c(3))).add(&v)),
    ] {
        let mut bad=Kernel::new(a,b).unwrap();
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
}

#[test]
fn power_shift_checks_the_slice_exponent_point_and_entire_residual() {
    use fe_kernel::RangeForm;
    let p=x().mul(&y()).scale(&q(3));
    let make=|p:Poly,n:u32| (f(p.add(&f(x().pow(n)).scale(&q(4)))), f(p).add(&f(x()).pow(n)));
    let (l,r)=make(p.clone(),4);
    let mut k=Kernel::new(l.clone(),r.clone()).unwrap();
    assert_eq!(k.classify_range().unwrap(),"power_shift");
    assert!(matches!(k.range_form(),Some(RangeForm::PowerShift{slopes:Some(ms),point:Some(t),..})
        if *ms==vec![q(0),q(2),q(-2)] && *t==q(-1)));
    assert_eq!(k.conclude().pw_families.len(),1);
    assert!(k.verify_piecewise(vec![q(0)],vec![c(0),c(1),c(0)]).is_err());
    for (a,b) in [
        make(x().mul(&y().pow(2)),4),make(p.clone(),3),
        (l.clone(),r.add(&c(1))),
        (l.clone(),f(p.clone()).add(&f(x()).pow(2))),
        (l,f(p.add(&c(2))).add(&f(x()).pow(4))),
    ] {
        let mut bad=Kernel::new(a,b).unwrap();
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
}

#[test]
fn punctured_even_shift_excludes_free_point_and_even_slices() {
    let make=|p:Poly,b:i64| (f(p.add(&f(y()).pow(2).scale(&q(2)))),
        f(p).add(&f(y().pow(2)).scale(&q(b))));
    let (l,r)=make(x().mul(&y()),8);
    let mut k=Kernel::new(l,r).unwrap();
    assert_eq!(k.classify_range().unwrap(),"even_shift");
    assert_eq!(k.conclude().families.len(),3);
    for (a,b) in [make(x().mul(&y()),-1),make(x().pow(2).mul(&y()),8)] {
        let mut bad=Kernel::new(a,b).unwrap();
        assert!(bad.classify_range().is_err());
        assert!(!bad.conclude().complete);
    }
}
