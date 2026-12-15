//! Invert the group of constant differences, then polarize its inverse.
use super::{slices, RangeForm};
use crate::{Atom, Poly, Q};
use num_traits::{One, Signed};

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if right.terms().len() != 2 {
        return None;
    }
    for (mon, c) in right.terms() {
        let [(Atom::Var(i), 2)] = mon.factors() else {
            continue;
        };
        if *i > 1 {
            continue;
        }
        let x = Poly::var(*i);
        let rem = right.sub(&x.pow(2).scale(c));
        let [(u, b)] = rem.terms() else { continue };
        let [(Atom::F(t), 1)] = u.factors() else {
            continue;
        };
        if !b.is_one() || !slices(t, 1 - *i) {
            continue;
        }
        let shift = arg.sub(t);
        let xf = x.mul(&Poly::f(x.clone()));
        let (_, a) = shift.terms().iter().find(|(w, _)| w == &xf.terms()[0].0)?;
        let h = -shift
            .terms()
            .iter()
            .find(|(w, _)| w == &x.terms()[0].0)
            .map(|(_, b)| b.clone())
            .unwrap_or_default()
            / a;
        if shift != xf.sub(&x.scale(&h)).scale(a) {
            continue;
        }
        let ratio = c / a;
        let mut roots = vec![];
        if ratio.is_positive() {
            let m = Q::new(ratio.numer().sqrt(), ratio.denom().sqrt());
            if &m * &m != ratio {
                return None;
            }
            roots = vec![(m.clone(), h.clone()), (-m, h.clone())];
        }
        return Some(RangeForm::Polarized {
            a: a.clone(),
            h,
            c: c.clone(),
            roots,
        });
    }
    None
}
