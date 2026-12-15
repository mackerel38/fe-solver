//! f(P+a f(k x^n))=f(P)+b f(x)^n, n even. On nonzero slices
//! the translations imply oddness unless f vanishes off the origin.
//! For g=a f, G=g∘g is additive along H=<im g>, and has fixed sign
//! on each half-line. Discrete H would give a rational nth root of 2;
//! dense H forces G linear by squeezing. See docs/TACTICS.md.
use super::{slices, RangeForm};
use crate::{poly::q, Atom, Poly, Q};
use num_traits::Signed;

fn exact_root(r: Q, d: u32) -> Option<Q> {
    let t = Q::new(r.numer().abs().nth_root(d), r.denom().nth_root(d));
    let t = if r.is_negative() { -t } else { t };
    (t.pow(d as i32) == r).then_some(t)
}

pub(super) fn classify(arg: &Poly, rhs: &Poly) -> Option<RangeForm> {
    for (mon, a) in arg.terms() {
        let [(Atom::F(z), 1)] = mon.factors() else {
            continue;
        };
        let [(power, k)] = z.terms() else { continue };
        let [(Atom::Var(i), n)] = power.factors() else {
            continue;
        };
        if *i > 1 || !(2..=16).contains(n) || n % 2 != 0 {
            continue;
        }
        let p = arg.sub(&Poly::f((**z).clone()).scale(a));
        if !slices(&p, 1 - i) || p.terms().iter().any(|(m, _)| m.factors().is_empty()) {
            continue;
        }
        let rem = rhs.sub(&Poly::f(p.clone()));
        let Some(b) = rem.leading_coeff() else {
            continue;
        };
        if rem != Poly::f(Poly::var(*i)).pow(*n).scale(&b) {
            continue;
        }
        // For x=0 a nonconstant polynomial P(0,y) has infinite range;
        // otherwise P(0,y)=0, so a point solution satisfies b c^(n-1)=-1.
        let point = if p
            .terms()
            .iter()
            .all(|(m, _)| m.factors().iter().any(|(v, _)| v == &Atom::Var(*i)))
        {
            Some(exact_root(-b.recip(), n - 1)?)
        } else {
            None
        };
        let r = a * k / b;
        let slopes = if *n == 2 && r == q(1) {
            None
        } else {
            let mut v = vec![q(0)];
            if *n > 2 && r.is_positive() {
                let m = exact_root(r, n - 2)?;
                v.extend([m.clone(), -m]);
            }
            Some(v)
        };
        return Some(RangeForm::PowerShift {
            a: a.clone(),
            k: k.clone(),
            b: b.clone(),
            n: *n,
            slopes,
            point,
        });
    }
    None
}
