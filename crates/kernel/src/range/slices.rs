//! Two restrictions of a root equation suffice. No inverse assumptions:
//! H's injectivity follows from the first restriction alone.
use super::RangeForm;
use crate::{poly::q, Poly, Q};
use num_traits::Signed;

fn coeff(p: &Poly, basis: &Poly) -> Option<Q> {
    p.terms()
        .iter()
        .find(|(m, _)| m == &basis.terms()[0].0)
        .map(|(_, v)| v.clone())
}

fn pair(u: &Poly, v: &Poly, r: &Poly, s: &Poly, t: i64, swapped: bool) -> Option<RangeForm> {
    let x = Poly::var(0);
    let fx = Poly::f(x.clone());
    let c = Poly::f(Poly::int(t));
    let a = coeff(u, &c.mul(&x))?;
    let b = coeff(u, &c.mul(&fx))?;
    let k = coeff(r, &fx)?;
    let d = &a * &a / &b;
    let e = &k - &d * q(t);
    if *u != c.mul(&x.scale(&a).add(&fx.scale(&b)))
        || *v != fx.mul(&Poly::int(t).scale(&a).add(&c.scale(&b)))
        || *r != fx.scale(&k)
        || *s != x.mul(&c).scale(&d).add(&fx.scale(&e))
    {
        return None;
    }
    // m=0 or b m²+a m=k/t. Decline if a real root isn't rational.
    let mut roots = vec![q(0)];
    let delta = &a * &a + q(4) * &b * &k / q(t);
    if !delta.is_negative() {
        let h = Q::new(delta.numer().sqrt(), delta.denom().sqrt());
        if &h * &h != delta {
            return None;
        }
        roots.extend([(-&a + &h) / (q(2) * &b), (-&a - &h) / (q(2) * &b)]);
        roots.sort();
        roots.dedup();
    }
    Some(RangeForm::SlicePair {
        a,
        b,
        k,
        t,
        swapped,
        roots,
    })
}

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    // Search filters only. Limit substitution costs for large powers.
    if arg.terms().len() < 2 || arg.terms().len() > 32 || right.terms().len() > 32 {
        return None;
    }
    for p in [arg, right] {
        let mut large = false;
        p.visit_atoms(&mut |a| {
            if let crate::Atom::F(z) = a {
                large |= z
                    .terms()
                    .iter()
                    .any(|(m, _)| m.factors().iter().any(|(_, e)| *e > 16))
            }
        });
        if large
            || p.terms()
                .iter()
                .any(|(m, _)| m.factors().iter().any(|(_, e)| *e > 16))
        {
            return None;
        }
    }
    let x = Poly::var(0);
    for t in [1, -1, 2] {
        let left = [x.clone(), Poly::int(t)];
        let rightward = [Poly::int(t), x.clone()];
        let u = arg.subst_vars(&left);
        let v = arg.subst_vars(&rightward);
        let r = right.subst_vars(&left);
        let s = right.subst_vars(&rightward);
        if let Some(form) = pair(&u, &v, &r, &s, t, false).or_else(|| pair(&v, &u, &s, &r, t, true))
        {
            return Some(form);
        }
    }
    None
}
