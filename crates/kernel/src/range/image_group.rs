//! All nonzero dilations act on the range, up to translations.
//! See TACTICS.md for the proof including the punctured-range case.
use super::{onto, RangeForm};
use crate::{poly::q, Atom, Poly, Q};
use num_traits::{Signed, Zero};

fn safe(p: &Poly, depth: usize) -> bool {
    depth > 0
        && p.terms().len() <= 16
        && p.terms().iter().all(|(m, _)| {
            m.factors().len() <= 4
                && m.factors().iter().all(|(a, e)| {
                    *e <= 8
                        && match a {
                            Atom::Var(i) => *i < 2,
                            Atom::F(t) => safe(t, depth - 1),
                            _ => false,
                        }
                })
        })
}

// At each slope, take one necessary nonzero polynomial in the
// intercept of degree <= 2. Check all its real roots by full substitution.
fn intercepts(u: &Poly, v: &Poly, b: &Q, d: &Q, m: &Q, pencil: bool) -> Option<Vec<Q>> {
    let x = Poly::var(0);
    let t = Poly::var(1);
    let eval = |p: &Poly| {
        p.transform(&mut |a| match a {
            Atom::F(z) => z.scale(m).add(&t),
            _ => Poly::from_atom(a),
        })
    };
    // y-coefficient vanishes since m(bm-d)=0.
    let p = eval(u)
        .add(&if pencil {
            x.mul(&t).scale(b)
        } else {
            t.scale(b)
        })
        .scale(m)
        .add(&t)
        .sub(&eval(v))
        .sub(&x.mul(&t).scale(d));
    // Coefficients in x also give necessary conditions. E.g. the
    // top-degree term can rule out a slope even for high-degree h.
    let mut by_x = std::collections::BTreeMap::<u32, Poly>::new();
    for (z, k) in p.terms() {
        let (mut i, mut j) = (0, 0);
        for (atom, n) in z.factors() {
            match atom {
                Atom::Var(0) => i = *n,
                Atom::Var(1) => j = *n,
                _ => return None,
            }
        }
        let v = by_x.entry(i).or_insert_with(Poly::zero);
        *v = v.add(&t.pow(j).scale(k));
    }
    let points = [0, 1, -1, 2]
        .into_iter()
        .map(|i| p.subst_vars(&[Poly::int(i), t.clone()]));
    for r in points.chain(by_x.into_values().rev()) {
        if r.is_zero() || r.total_degree() > 2 {
            continue;
        }
        let mut c = [q(0), q(0), q(0)];
        for (z, k) in r.terms() {
            c[z.degree() as usize] = k.clone();
        }
        let [e, l, a] = c;
        let mut roots = vec![];
        if a.is_zero() {
            if !l.is_zero() {
                roots.push(-e / l);
            }
        } else {
            let det = &l * &l - q(4) * &a * &e;
            if !det.is_negative() {
                let s = Q::new(det.numer().sqrt(), det.denom().sqrt());
                if &s * &s != det {
                    continue;
                }
                roots.push((-&l + &s) / (q(2) * &a));
                if !s.is_zero() {
                    roots.push((-l - s) / (q(2) * a));
                }
            }
        }
        roots.retain(|h| {
            p.subst_vars(&[x.clone(), Poly::constant(h.clone())])
                .is_zero()
        });
        return Some(roots);
    }
    None
}

pub(super) fn classify(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if right.terms().len() != 2 || !safe(arg, 3) || !safe(right, 2) {
        return None;
    }
    for (i, j) in [(0, 1), (1, 0)] {
        let x = Poly::var(i);
        for (z, d) in right.terms() {
            let Some(y) = z.factors().iter().find_map(|(a, _)| match a {
                Atom::F(t) if onto(t, j) => Some((**t).clone()),
                _ => None,
            }) else {
                continue;
            };
            let v = right.sub(&x.mul(&Poly::f(y.clone())).scale(d));
            let [(w, _)] = v.terms() else { continue };
            let ok = match w.factors() {
                [(Atom::Var(r), n)] => *r == i && n % 2 == 0,
                [(Atom::F(t), n)] => {
                    **t == x && n % 2 == 0 || *n == 1 && (2..=8).step_by(2).any(|e| **t == x.pow(e))
                }
                _ => v == x.mul(&Poly::f(x.clone())).scale(&v.terms()[0].1),
            };
            // Split W(x) f(Y) off exactly; no terms involving Y may remain.
            let fx = Poly::f(x.clone());
            let fy = Poly::f(y.clone());
            let coeff = |z: &Poly| {
                arg.terms()
                    .iter()
                    .find(|(a, _)| a == &z.terms()[0].0)
                    .map(|(_, c)| c.clone())
                    .unwrap_or_default()
            };
            let p = coeff(&x.mul(&fy));
            let r = coeff(&fx.mul(&fy));
            let pencil = !p.is_zero() || !r.is_zero();
            let wy = x.scale(&p).add(&fx.scale(&r)).mul(&fy);
            let paired = v == fx.scale(&v.terms()[0].1)
                && arg.sub(&wy).terms().len() == 1
                && arg.sub(&wy) == fx.scale(&arg.sub(&wy).terms()[0].1);
            if !ok && !(pencil && paired) {
                continue;
            }
            let fxy = Poly::f(x.mul(&y));
            let (b, u) = if pencil {
                (&p, arg.sub(&wy))
            } else {
                let Some((_, b)) = arg.terms().iter().find(|(w, _)| w == &fxy.terms()[0].0) else {
                    continue;
                };
                (b, arg.sub(&fxy.scale(b)))
            };
            if u.vars().iter().any(|r| *r != i) || u.total_degree() > 8 {
                continue;
            }
            let swap = |p: &Poly| {
                if i == 1 {
                    p.subst_vars(&[Poly::var(1), Poly::var(0)])
                } else {
                    p.clone()
                }
            };
            let mut roots = vec![];
            let slopes = if r.is_zero() {
                vec![q(0), d / b]
            } else {
                let mut ms = vec![q(0)];
                let delta = &p * &p + q(4) * &r * d;
                if !delta.is_negative() {
                    let t = Q::new(delta.numer().sqrt(), delta.denom().sqrt());
                    if &t * &t != delta {
                        return None;
                    }
                    ms.extend([(-&p + &t) / (q(2) * &r), (-&p - t) / (q(2) * &r)]);
                    ms.sort();
                    ms.dedup();
                }
                ms
            };
            for m in slopes {
                if !r.is_zero() && !m.is_zero() {
                    // W(x) must be proportional to x, hence h=0.
                    let eval = |z: &Poly| {
                        z.transform(&mut |a| match a {
                            Atom::F(t) => t.scale(&m),
                            _ => Poly::from_atom(a),
                        })
                    };
                    if eval(&u).scale(&m) == eval(&v) {
                        roots.push((m, q(0)))
                    }
                } else {
                    for h in intercepts(&swap(&u), &swap(&v), b, d, &m, pencil)? {
                        roots.push((m.clone(), h));
                    }
                }
            }
            if pencil {
                return Some(RangeForm::ImagePencil {
                    p,
                    r,
                    d: d.clone(),
                    roots,
                });
            }
            return Some(RangeForm::ImageGroup {
                b: b.clone(),
                d: d.clone(),
                roots,
            });
        }
    }
    None
}
