//! Full root certificate for f(U(x)+b W(x) f(y))=V(x)+f(dxy).
//! Collisions propagate through every dilation. For V=k x^n the stabilizer
//! has order at most two. The even branch is decided by comparing a ray
//! at x=1/d to the same equation for large x, NOT by assuming regularity.
//! For V=k x^p f(x)^q (p,q odd), U is even and invariant under the
//! stabilizer up to a power of it: this forces oddness and injectivity.
//! In the odd branch the image is closed under both translations ±V(1/d),
//! which makes f affine on a scaled copy of its range. See docs/TACTICS.md.
use super::RangeForm;
use crate::{poly::q, Atom, Poly, Q};
use num_traits::{One, Signed};

fn root(t: &Q) -> Option<Q> {
    if !t.is_positive() {
        return None;
    }
    let m = Q::new(t.numer().sqrt(), t.denom().sqrt());
    (&m * &m == *t).then_some(m)
}

// Return (p,q) for x^p f(x)^q. Only small exponents are expanded.
fn powers(t: &Poly, i: u32) -> Option<(u32, u32)> {
    let [(m, _)] = t.terms() else { return None };
    let (mut p, mut r) = (0, 0);
    for (a, e) in m.factors() {
        if *e > 16 {
            return None;
        }
        match a {
            Atom::Var(j) if *j == i => p = *e,
            Atom::F(x) if **x == Poly::var(i) => r = *e,
            _ => return None,
        }
    }
    Some((p, r))
}

pub(super) fn classify(arg: &Poly, rhs: &Poly) -> Option<RangeForm> {
    if arg.terms().len() != 2 || rhs.terms().len() != 2 {
        return None;
    }
    for (m, s) in rhs.terms() {
        let [(Atom::F(t), 1)] = m.factors() else {
            continue;
        };
        if !s.is_one() {
            continue;
        }
        let Some(d) = t.leading_coeff() else { continue };
        if **t != Poly::var(0).mul(&Poly::var(1)).scale(d) {
            continue;
        }
        let v = rhs.sub(&Poly::f((**t).clone()));
        let k = v.leading_coeff()?;
        for i in 0..=1 {
            let Some((p, r)) = powers(&v, i) else {
                continue;
            };
            let mixed = p % 2 == 1 && r % 2 == 1;
            if !mixed && !(p >= 2 && p % 2 == 0 && r == 0) {
                continue;
            }
            let x = Poly::var(i);
            let fx = Poly::f(x.clone());
            let fy = Poly::f(Poly::var(1 - i));
            for product in [true, false] {
                let basis = if product { &fx } else { &x }.mul(&fy);
                let Some((_, b)) = arg.terms().iter().find(|(m, _)| *m == basis.terms()[0].0)
                else {
                    continue;
                };
                let u = arg.sub(&basis.scale(b));
                let a = u.leading_coeff()?;
                // U=a x^n, a f(l x^n), a f(x)^n, or a x^j f(x)^s
                // with j,s odd. Restrict the latter two to V=k x^p.
                let (j, h, inner) = if let Some((j, h)) = powers(&u, i) {
                    if j + h == 0
                        // Leave pure f(x)^h with W=x to the existing RayComposition rule.
                        || (!product && h > 0)
                        || (j + h) % 2 != 0
                        || (j > 0 && h > 0 && (j % 2 == 0 || !product))
                        || (mixed && (h != 0 || !product))
                    {
                        continue;
                    }
                    (j, h, None)
                } else {
                    let [(mon, _)] = u.terms() else { continue };
                    let [(Atom::F(z), 1)] = mon.factors() else {
                        continue;
                    };
                    let Some((n, 0)) = powers(z, i) else { continue };
                    if n == 0 || n % 2 != 0 {
                        continue;
                    }
                    (n, 0, Some(z.leading_coeff()?.clone()))
                };
                let mut roots = vec![];
                if mixed {
                    roots.push(q(0))
                }
                let ratio = d / b;
                let slopes = if product {
                    if ratio.is_positive() {
                        let t = root(&ratio)?;
                        vec![-&t, t]
                    } else {
                        vec![]
                    }
                } else {
                    vec![ratio.clone()]
                };
                for slope in slopes {
                    let eval = |p: &Poly| {
                        p.transform(&mut |atom| match atom {
                            Atom::F(z) => z.scale(&slope),
                            other => Poly::from_atom(other),
                        })
                    };
                    if eval(arg).scale(&slope) == eval(rhs) {
                        roots.push(slope)
                    }
                }
                let mut abs = None;
                if !mixed && product && (j == 0 || h == 0) && j + h == p {
                    // m|x| gives U=u0 |x|^p and cross coefficient b m².
                    // Equality of absolute value and sum requires equal signs.
                    let m = root(&ratio.abs())? * k.signum();
                    let u0 = match inner {
                        Some(l) => a * &m * l.abs(),
                        None => a * m.clone().pow(h as i32),
                    };
                    if u0.signum() == b.signum() && &m * u0.abs() == *k {
                        abs = Some(m)
                    }
                }
                return Some(RangeForm::Mirror {
                    b: b.clone(),
                    d: d.clone(),
                    mixed,
                    product,
                    roots,
                    abs,
                });
            }
        }
    }
    None
}
