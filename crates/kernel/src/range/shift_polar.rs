//! Complete classification by polarization on the shift subgroup H.
//! For g=a f, g(t+g(x²))=g(t)+x g(x). Oddness gives g(R) ⊂ H,
//! g²(x²)=x g(x). Polarizing along h ∈ H gives x g(h)+h g(x) ∈ H.
//! At g(1) ≠ 0 this forces H=R; otherwise g²|H=g|H/2 forces g=0.
//! In the additive case the derivation g-g(1)I vanishes by a second
//! polarization. See docs/TACTICS.md for all subgroup details.
//! Reverse orientation: shifts x g(x) have increment g(x²). The maps
//! S(h)=g(h)+g(1)h on H satisfy g(S(h))=2g(h). This forces full H
//! unless g=0, then polarization gives injectivity or an impossible
//! direct sum with both summands squaring into the same subfield.
use super::{slices, RangeForm};
use crate::{poly::q, Poly};

pub(super) fn classify(arg: &Poly, rhs: &Poly) -> Option<RangeForm> {
    for i in 0..=1 {
        let x = Poly::var(i);
        let square = Poly::f(x.pow(2));
        let product = x.mul(&Poly::f(x.clone()));
        if let Some((_, a)) = arg.terms().iter().find(|(m, _)| *m == product.terms()[0].0) {
            let t = arg.sub(&product.scale(a));
            if slices(&t, 1 - i) && *rhs == Poly::f(t).add(&square) {
                return Some(RangeForm::ShiftPolar {
                    reverse: true,
                    a: a.clone(),
                    roots: vec![q(0), a.recip()],
                });
            }
        }
        let Some((_, a)) = arg.terms().iter().find(|(m, _)| *m == square.terms()[0].0) else {
            continue;
        };
        let t = arg.sub(&square.scale(a));
        if t.terms().iter().all(|(m, _)| !m.factors().is_empty())
            && slices(&t, 1 - i)
            && *rhs == Poly::f(t).add(&x.mul(&Poly::f(x.clone())))
        {
            return Some(RangeForm::ShiftPolar {
                reverse: false,
                a: a.clone(),
                roots: vec![q(0), a.recip()],
            });
        }
    }
    None
}
