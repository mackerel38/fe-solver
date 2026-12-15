//! Pin the inverse on the image using two opposing translations.
//! Search for a pivot t=1/k. Only the indicated slices and the zero
//! propagation property are needed; extra polynomial terms are allowed.
use super::RangeForm;
use crate::{poly::q, Atom, Poly, Q};
use num_traits::Signed;

fn harmless(p: &Poly, x: &Poly, y: &Poly, t: &Q) -> bool {
    let fx = Poly::f(x.clone());
    let fy = Poly::f(y.clone());
    // A factor f(x) propagates every nonzero zero to the full line.
    for (m, _) in p.terms() {
        let mut has_fx = false;
        for (v, e) in m.factors() {
            if *e > 24 {
                return false;
            }
            let z = Poly::from_atom(v.clone());
            has_fx |= z == fx;
            if z != fx && z != fy && z != *x && z != *y {
                return false;
            }
        }
        if !has_fx {
            return false;
        }
    }
    // Substitution in the independent coordinates x,y; f-values remain
    // symbolic (e.g. f(0)). In particular this does not assume f(0)=0.
    for (u, s) in [
        (x, q(0)),
        (y, q(0)),
        (x, t.clone()),
        (x, -t),
        (y, t.clone()),
    ] {
        if !p
            .transform(&mut |a| {
                let v = Poly::from_atom(a);
                if v == *u {
                    Poly::constant(s.clone())
                } else {
                    v
                }
            })
            .is_zero()
        {
            return false;
        }
    }
    true
}

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() < 2 || arg.terms().len() > 96 || right.terms().len() > 96 {
        return None;
    }
    for (m, a) in arg.terms() {
        let [(Atom::F(x), 2)] = m.factors() else {
            continue;
        };
        let j = if **x == Poly::var(0) {
            1
        } else if **x == Poly::var(1) {
            0
        } else {
            continue;
        };
        let y = Poly::var(j);
        let xy = x.mul(&y);
        let fx = Poly::f((**x).clone());
        let fy = Poly::f(y.clone());
        let extra = arg.sub(&fx.mul(&fx.add(&fy)).scale(a));
        for (n, c) in right.terms() {
            let [(Atom::F(z), 1)] = n.factors() else {
                continue;
            };
            let [(mono, k)] = z.terms() else { continue };
            if *c != q(1) || *mono != xy.terms()[0].0 {
                continue;
            }
            let rest = right.sub(&Poly::f((**z).clone())).sub(&x.mul(&fx).scale(k));
            if !harmless(&extra, x, &y, &k.recip()) || !harmless(&rest, x, &y, &k.recip()) {
                continue;
            }
            let mut roots = vec![q(0)];
            let square = k / a;
            if square.is_positive() {
                let s = Q::new(square.numer().sqrt(), square.denom().sqrt());
                if &s * &s != square {
                    return None;
                }
                for slope in [-&s, s] {
                    // Every atom of either residual is x,y,f(x),f(y).
                    // A nonzero formal polynomial cannot vanish on all R².
                    let eval = |p: &Poly| {
                        p.transform(&mut |v| match v {
                            Atom::F(u) => u.scale(&slope),
                            _ => Poly::from_atom(v),
                        })
                    };
                    if eval(&extra).scale(&slope) == eval(&rest) {
                        roots.push(slope);
                    }
                }
            }
            return Some(RangeForm::ImagePivot {
                a: a.clone(),
                k: k.clone(),
                swapped: j == 0,
                roots,
            });
        }
    }
    None
}

// Match independent onto substitutions. Coefficients are determined
// before comparing both full polynomials, never inferred by sampling.
pub(super) fn commute(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 48 || right.terms().len() != 2 {
        return None;
    }
    for (m, h) in right.terms() {
        let [(Atom::F(x), 2)] = m.factors() else {
            continue;
        };
        if x.terms().len() > 32 {
            continue;
        }
        for (n, c) in arg.terms() {
            let [(Atom::F(u), 1), (Atom::F(v), 1)] = n.factors() else {
                continue;
            };
            let y = if x == u {
                v
            } else if x == v {
                u
            } else {
                continue;
            };
            if y.terms().len() > 32
                || !(super::onto(x, 0) && super::onto(y, 1)
                    || super::onto(x, 1) && super::onto(y, 0))
            {
                continue;
            }
            let fx = Poly::f((**x).clone());
            let fy = Poly::f((**y).clone());
            let part = x.mul(&fx);
            let rem = arg.sub(&fx.mul(&fy).scale(c));
            let Some(r) = rem.leading_coeff() else {
                continue;
            };
            let b = r / part.leading_coeff()?;
            let k = &b * &b / c;
            let ratio = h / &b;
            if ratio < q(1)
                || rem != part.scale(&b)
                || *right != fx.pow(2).scale(h).add(&Poly::f(x.mul(y).scale(&k)))
            {
                continue;
            }
            let mut roots = vec![q(0)];
            if ratio == q(1) {
                roots.extend([-&k / &b, &k / &b]);
            }
            return Some(RangeForm::SquareCommute { b, k, ratio, roots });
        }
    }
    None
}
