//! Graph closure under a bilinear operation. The coefficient extraction
//! only proposes parameters; the complete identity is always rechecked.
use super::{onto, RangeForm};
use crate::{poly::q, Atom, Poly, Q};
use num_traits::{Signed, Zero};

fn coefficient(p: &Poly, single: &Poly) -> Q {
    let (m, _) = &single.terms()[0];
    p.terms()
        .iter()
        .find(|(n, _)| m == n)
        .map(|(_, v)| v.clone())
        .unwrap_or_else(|| q(0))
}
fn component(p: &Poly) -> Option<(Poly, Q)> {
    let (m, v) = p.terms().iter().find(|(m, _)| !m.factors().is_empty())?;
    let [(Atom::Var(i), e)] = m.factors() else {
        return None;
    };
    Some((Poly::var(*i).pow(*e), v.clone()))
}

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 140 || right.terms().len() > 1200 {
        return None;
    }
    let functions: Vec<_> = arg
        .top_atoms()
        .into_iter()
        .filter_map(|a| match a {
            Atom::F(x) => Some(x),
            _ => None,
        })
        .collect();
    let [x, y] = functions.as_slice() else {
        return None;
    };
    if x.terms().len() > 32
        || y.terms().len() > 32
        || !(onto(x, 0) && onto(y, 1) || onto(y, 0) && onto(x, 1))
    {
        return None;
    }
    let fx = Poly::f((**x).clone());
    let fy = Poly::f((**y).clone());
    let (s, v) = component(x)?;
    let (t, w) = component(y)?;
    let a = coefficient(arg, &s.mul(&fy)) / &v;
    let b = coefficient(arg, &t.mul(&fx)) / &w;
    if a.is_zero() || b.is_zero() {
        return None;
    }
    let u = coefficient(x, &Poly::one()) - coefficient(arg, &fy) / &a;
    let h = coefficient(arg, &s) / (&a * &v);
    let c = coefficient(right, &s.mul(&t)) / (v * w);
    let d = coefficient(right, &fx.mul(&fy));
    let aa = &a * &a;
    let bb = &b * &b;
    let dd = &d * &d;
    // The first-coordinate difference vanishes. The second-coordinate
    // difference must not vanish identically on a spanning graph.
    if c.is_zero() || (!d.is_zero() && aa != bb) || (aa == dd && bb == dd) {
        return None;
    }
    let shift = Poly::constant(u.clone());
    let off = Poly::constant(h.clone());
    let xx = x.sub(&shift);
    let yy = y.sub(&shift);
    let p = fx.add(&off);
    let r = fy.add(&off);
    if *arg != shift.add(&xx.mul(&r).scale(&a)).add(&yy.mul(&p).scale(&b))
        || right.add(&off) != xx.mul(&yy).scale(&c).add(&p.mul(&r).scale(&d))
    {
        return None;
    }
    let den = &a + &b - &d;
    let roots = if den.is_zero() || den.is_positive() != c.is_positive() {
        vec![]
    } else {
        let z = &c / den;
        let m = Q::new(z.numer().sqrt(), z.denom().sqrt());
        if &m * &m != z {
            return None;
        }
        vec![-&m, m]
    };
    Some(RangeForm::GraphPair {
        a,
        b,
        c,
        d,
        u,
        h,
        roots,
    })
}
