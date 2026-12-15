//! Rigidity of multiplicative fibers via cancellation of the outer argument.
//! Match the *whole* equation f(x^p(a x+b f(y)))=V(x)+f(d x^p y).
//! For nonconstant f, a collision f(u)=f(v) propagates under every
//! simultaneous dilation (p odd). In particular f(t)=f(0) forces t=0.
//! If f(0)=0 then V(x)=f(a x^(p+1)); at x=-b f(y)/a the outer input
//! vanishes. A ratio h stabilizing f preserves the RHS at hx, so the
//! outer input must vanish there too. Thus h=1 and f injective.
//! Comparing (-x,-y) gives oddness; cancellation now forces b f(y)=d y.
//! If c=f(0)!=0, V(0)=0 and V(-bc/a)=0 force V=k x^p f(x).
//! Its nonzero zero z=-bc/a is unique by the y=0 equation, so again
//! h=1. At x=z injectivity gives f(y)=c+d y/b; substitution requires
//! a=k=d. Constant solutions and the zero-intercept line are rechecked.
use super::RangeForm;
use crate::{Atom, Poly};
use num_traits::Zero;

pub(super) fn classify(arg: &Poly, rhs: &Poly) -> Option<RangeForm> {
    if arg.terms().len() != 2 || rhs.terms().len() != 2 {
        return None;
    }
    for (m, b) in arg.terms() {
        let [(Atom::Var(i), p), (Atom::F(y), 1)] = m.factors() else {
            continue;
        };
        if *i > 1 || *p > 31 || p % 2 != 1 || **y != Poly::var(1 - *i) {
            continue;
        }
        let x = Poly::var(*i);
        let xp = x.pow(*p);
        let a = arg
            .sub(&xp.mul(&Poly::f((**y).clone())).scale(b))
            .leading_coeff()?
            .clone();
        if *arg != xp.mul(&x.scale(&a).add(&Poly::f((**y).clone()).scale(b))) {
            continue;
        }
        for (u, w) in rhs.terms() {
            let [(Atom::F(t), 1)] = u.factors() else {
                continue;
            };
            if *w != crate::poly::q(1) {
                continue;
            }
            let Some(d) = t.leading_coeff() else { continue };
            if **t != xp.mul(y).scale(d) {
                continue;
            }
            let v = rhs.sub(&Poly::f((**t).clone()));
            let k = v.leading_coeff()?;
            let fx = Poly::f(x.clone());
            let mixed = v == xp.mul(&fx).scale(k);
            let [(n, _)] = v.terms() else { continue };
            let allowed = match n.factors() {
                [(Atom::Var(j), e)] => i == j && *e <= 32,
                [(Atom::F(z), e)] => {
                    *e <= 32
                        && z.terms().len() == 1
                        && matches!(z.terms()[0].0.factors(),[(Atom::Var(j),l)] if j==i && *l<=32)
                }
                _ => mixed,
            };
            if !allowed {
                continue;
            }
            let slope = d / b;
            let fits = |m: &crate::Q| {
                let eval = |z: &Poly| {
                    z.transform(&mut |atom| match atom {
                        Atom::F(t) => t.scale(m),
                        other => Poly::from_atom(other),
                    })
                };
                eval(arg).scale(m) == eval(rhs)
            };
            let mut roots = vec![];
            if fits(&crate::Q::zero()) {
                roots.push(crate::Q::zero());
            }
            if fits(&slope) {
                roots.push(slope);
            }
            return Some(RangeForm::Fibers {
                p: *p,
                a: a.clone(),
                b: b.clone(),
                d: d.clone(),
                free: mixed && k == d && k == &a,
                roots,
            });
        }
    }
    None
}
