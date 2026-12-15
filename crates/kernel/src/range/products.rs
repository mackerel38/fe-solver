//! Two product-separation theorems. Only called on the full root equation.
//! No arithmetic on unbounded powers of composite expressions here.
use super::{onto, RangeForm};
use crate::{poly::q, Atom, Poly, Q};
use num_traits::{Signed, Zero};

// A cheap search for a factor, not a completeness assumption. On failure
// or irrational residual roots, decline the certificate altogether.
fn slopes(a: &Q, d: &Q, b: &Q, c: &Q) -> Option<Vec<Q>> {
    for n in 1..=12 {
        for j in 1..=12 {
            for t in [q(n) / q(j), -q(n) / q(j)] {
                let h = d + a * &t;
                let k = &h * &t - c;
                if &k * &t != *b {
                    continue;
                }
                // (Z-t)(a Z^2+h Z+k)
                let mut roots = vec![t];
                let delta = &h * &h - q(4) * a * k;
                if !delta.is_negative() {
                    let s = Q::new(delta.numer().sqrt(), delta.denom().sqrt());
                    if &s * &s != delta {
                        return None;
                    }
                    roots.extend([(&s - &h) / (q(2) * a), (-s - h) / (q(2) * a)]);
                    roots.sort();
                    roots.dedup();
                }
                return Some(roots);
            }
        }
    }
    None
}
fn coefficient(poly: &Poly, basis: &Poly) -> Option<Q> {
    let m = &basis.terms().first()?.0;
    poly.terms()
        .iter()
        .find(|(u, _)| u == m)
        .map(|(_, v)| v / &basis.terms()[0].1)
}
pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    for (m, a) in arg.terms() {
        let [(Atom::F(x), 1), (Atom::F(y), 1)] = m.factors() else {
            continue;
        };
        if !(onto(x, 0) && onto(y, 1) || onto(x, 1) && onto(y, 0)) {
            continue;
        }
        let xy = x.mul(y);
        let fxy = Poly::f(xy.clone());
        let prod = Poly::f((**x).clone()).mul(&Poly::f((**y).clone()));
        let d = coefficient(arg, &fxy).unwrap_or_else(Q::zero);
        if *arg != prod.scale(a).add(&fxy.scale(&d)) {
            continue;
        }
        let b = coefficient(right, &xy)?;
        let c = coefficient(right, &fxy)?;
        if *right == xy.scale(&b).add(&fxy.scale(&c)) {
            let roots = slopes(a, &d, &b, &c)?;
            return Some(RangeForm::Character {
                a: a.clone(),
                d,
                b,
                c,
                roots,
            });
        }
    }
    for (i, j) in [(0, 1), (1, 0)] {
        let x = Poly::var(i);
        let fx = Poly::f(x.clone());
        for (m, a) in arg.terms() {
            let [(Atom::Var(v), p), (Atom::F(w), 1)] = m.factors() else {
                continue;
            };
            if *v != i || **w != x || *p > 32 || p % 2 == 0 {
                continue;
            }
            let rest = arg.sub(&x.pow(*p).mul(&fx).scale(a));
            let [(u, b)] = rest.terms() else { continue };
            let (r, y) = match u.factors() {
                [(Atom::F(t), 1), (Atom::F(s), 1)] if **t == x => (0, s),
                [(Atom::F(t), 1), (Atom::F(s), 1)] if **s == x => (0, t),
                [(Atom::Var(k), n), (Atom::F(t), 1), (Atom::F(s), 1)] if *k == i && **t == x => {
                    (*n, s)
                }
                [(Atom::Var(k), n), (Atom::F(t), 1), (Atom::F(s), 1)] if *k == i && **s == x => {
                    (*n, t)
                }
                _ => continue,
            };
            if r % 2 != 0 || r >= *p || !onto(y, j) {
                continue;
            }
            let z = x.pow(*p + 1);
            let t = x.pow(r + 1).mul(y);
            let mut c = None;
            let mut d = None;
            for (m, h) in right.terms() {
                let [(Atom::F(s), 1)] = m.factors() else {
                    continue;
                };
                if *h != q(1) {
                    continue;
                }
                if let Some(k) = coefficient(s, &z) {
                    if **s == z.scale(&k) {
                        c = Some(k)
                    }
                }
                if let Some(k) = coefficient(s, &t) {
                    if **s == t.scale(&k) {
                        d = Some(k)
                    }
                }
            }
            if let (Some(c), Some(d)) = (c, d) {
                if *right == Poly::f(z.scale(&c)).add(&Poly::f(t.scale(&d))) {
                    return Some(RangeForm::Orbit {
                        p: *p,
                        r,
                        a: a.clone(),
                        b: b.clone(),
                        c,
                        d,
                    });
                }
            }
        }
    }
    None
}
