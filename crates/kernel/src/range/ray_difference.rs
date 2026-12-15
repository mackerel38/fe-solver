//! Recover all translations by taking mixed finite differences of shifts.
use super::{slices, RangeForm};
use crate::{Atom, Poly};
use num_traits::Signed;

pub(super) fn classify(arg: &Poly, rhs: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 34 || rhs.terms().len() > 34 {
        return None;
    }
    for (v, a) in arg.terms() {
        let [(Atom::Var(i), 2)] = v.factors() else {
            continue;
        };
        if *i > 1 || !a.is_positive() {
            continue;
        }
        let j = 1 - *i;
        let x = Poly::var(*i);
        let inner = arg.sub(&x.pow(2).scale(a));
        let outer = rhs.sub(&x.mul(&Poly::f(x.clone())).scale(a));
        let Some((first, _)) = inner.terms().first() else {
            continue;
        };
        let Some(l) = outer.leading_coeff() else {
            continue;
        };
        for (atom, n) in first.factors() {
            let Atom::F(p) = atom else { continue };
            let fp = Poly::f((**p).clone());
            // kind 0=P f(P), 1=f(P), 2=f(P)^2, 3=f(nonnegative ray),
            // 4=P f(P) with different output f(a P^2).
            let (mut kind, z) = if slices(p, j) {
                match n {
                    1 if inner.terms().len() == 1 && first.factors().len() == 1 => (1, fp),
                    1 if p.terms().len() <= 20
                        && p.terms().iter().all(|(w, _)| w.degree() <= 32) =>
                    {
                        (0, p.mul(&fp))
                    }
                    2 => (2, fp.pow(2)),
                    _ => continue,
                }
            } else {
                let [(w, k)] = p.terms() else { continue };
                if *n != 1
                    || !k.is_positive()
                    || !w
                        .factors()
                        .iter()
                        .all(|(u, e)| matches!(u,Atom::Var(r) if *r<=1) && e % 2 == 0)
                    || !w.factors().iter().any(|(u, _)| *u == Atom::Var(j))
                {
                    continue;
                }
                (3, fp)
            };
            let b = inner.leading_coeff()? / z.leading_coeff()?;
            if inner != z.scale(&b) {
                continue;
            }
            // Preserve the existing LinearRay proof for independent full-image shifts.
            if kind == 1 && super::onto(p, j) {
                continue;
            }
            let mut d = l / z.leading_coeff()?;
            if outer != z.scale(&d) {
                if kind != 0 || outer != Poly::f(p.pow(2).scale(a)).scale(l) {
                    continue;
                }
                kind = 4;
                d = l.clone();
            }
            if kind == 0
                && !p.subst_vars(&[Poly::zero(), Poly::zero()]).is_zero()
                && !super::onto(p, j)
            {
                continue;
            }
            let m = if kind == 4 { a * &d / &b } else { &d / &b };
            return Some(RangeForm::RayDifference {
                a: a.clone(),
                b,
                d,
                m,
                kind,
            });
        }
    }
    None
}
