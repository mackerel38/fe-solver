//! Compare the two diagonal evaluations at reciprocal points.
//! Only classify the full root relation; never assume f is regular.
use super::{onto, RangeForm};
use crate::{poly::q, Atom, Poly, Q};
use num_traits::Signed;

// Read the coefficient of a single atom (None: the constant term).
fn coeff(p: &Poly, token: Option<&Poly>) -> Q {
    for (m, v) in p.terms() {
        match (m.factors(), token) {
            ([], None) => return v.clone(),
            ([(a, 1)], Some(t)) if &Poly::from_atom(a.clone()) == t => return v.clone(),
            _ => {}
        }
    }
    q(0)
}

// For independent X,Y, only (X-u)(f(Y)+d) contributes terms
// containing a positive power of the X-variable and f(Y).
fn weight(p: &Poly, x: &Poly, y: &Poly) -> Option<Q> {
    for (m, v) in p.terms() {
        let [(Atom::Var(i), e), (Atom::F(z), 1)] = m.factors() else {
            continue;
        };
        if **z == *y {
            for (n, w) in x.terms() {
                if matches!(n.factors(), [(Atom::Var(j), h)] if i==j && e==h) {
                    return Some(v / w);
                }
            }
        }
    }
    None
}

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 4 || right.terms().len() > 160 {
        return None;
    }
    let mut mixed = arg.terms().iter().filter(|(m, _)| m.factors().len() == 2);
    let (m, k) = mixed.next()?;
    if mixed.next().is_some() {
        return None;
    }
    let [(Atom::F(x), 1), (Atom::F(y), 1)] = m.factors() else {
        return None;
    };
    if x.terms().len() > 32
        || y.terms().len() > 32
        || !(onto(x, 0) && onto(y, 1) || onto(x, 1) && onto(y, 0))
    {
        return None;
    }
    let fx = Poly::f((**x).clone());
    let d = coeff(arg, Some(&fx)) / k;
    let u = coeff(arg, None) - k * &d * &d;
    let shift = Poly::constant(u.clone());
    let off = Poly::constant(d.clone());
    let gx = fx.add(&off);
    let gy = Poly::f((**y).clone()).add(&off);
    let a = weight(right, x, y)?;
    let b = weight(right, y, x)?;
    if *arg != shift.add(&gx.mul(&gy).scale(k))
        || right.add(&off)
            != x.sub(&shift)
                .mul(&gy)
                .scale(&a)
                .add(&y.sub(&shift).mul(&gx).scale(&b))
    {
        return None;
    }
    let square = (&a + &b) / k;
    let mut roots = vec![q(0)];
    if square.is_positive() {
        let s = Q::new(square.numer().sqrt(), square.denom().sqrt());
        if &s * &s != square {
            return None; // cannot list irrational slopes as rational polynomials
        }
        roots.extend([-&s, s]);
    }
    Some(RangeForm::Reciprocal {
        a,
        b,
        k: k.clone(),
        u,
        d,
        roots,
    })
}
