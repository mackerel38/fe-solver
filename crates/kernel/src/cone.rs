//! Multiplicative two-colour cone. Take any Q-linear L:R -> Q killing
//! log |q| for every nonzero rational q. Colour t != 0 by L(log|t|)>0.
//! Within each sign and colour use the prescribed rational slope. Since
//! each colour is closed under multiplication the colour of xy is one
//! of x,y's colours. Zero is handled separately. Any unequal row gives
//! > continuum many functions: extend a basis of the countable span of
//! log |Q*|, assigning +1 or -1 independently to all added vectors.
use crate::{poly::q, Atom, Poly};
use num_traits::Signed;

pub(crate) fn verify(lhs: &Poly, rhs: &Poly, r: &[i8; 4]) -> Result<(), String> {
    if r[0] == r[1] && r[2] == r[3] {
        return Err("色による自由度なし".into());
    }
    let diff = lhs.sub(rhs);
    for sx in [1, -1, 0] {
        for sy in [1, -1, 0] {
            for [cx, cy, cxy] in [
                [0, 0, 0],
                [1, 1, 1],
                [0, 1, 0],
                [0, 1, 1],
                [1, 0, 0],
                [1, 0, 1],
            ] {
                let mut ok = true;
                let result = diff.transform(&mut |a| match a {
                    Atom::Var(i @ 0..=1) => Poly::var(i).scale(&q([sx, sy][i as usize])),
                    Atom::F(t) => {
                        // Variables here denote positive magnitudes. The zero
                        // inputs have already been eliminated by substitution.
                        let Some((m, c)) = t.terms().first() else {
                            return Poly::zero();
                        };
                        let j = if c.is_positive() { 0 } else { 2 };
                        if t.terms()
                            .iter()
                            .any(|(_, u)| u.is_positive() != c.is_positive())
                        {
                            ok = false;
                            return Poly::zero();
                        }
                        if r[j] == r[j + 1] {
                            return t.scale(&q(r[j] as i64));
                        }
                        if t.terms().len() != 1 {
                            ok = false;
                            return Poly::zero();
                        }
                        let mut deg = [0; 2];
                        for (atom, n) in m.factors() {
                            match atom {
                                Atom::Var(i @ 0..=1) => deg[*i as usize] = *n,
                                _ => {
                                    ok = false;
                                    return Poly::zero();
                                }
                            }
                        }
                        // Factor into powers of xy and of the leftover variable.
                        let col = match deg {
                            [0, 0] => 0,
                            [_, 0] => cx,
                            [0, _] => cy,
                            [i, k] if i == k || (if i > k { cx } else { cy }) == cxy => cxy,
                            _ => {
                                ok = false;
                                return Poly::zero();
                            }
                        };
                        t.scale(&q(r[j + col] as i64))
                    }
                    _ => {
                        ok = false;
                        Poly::zero()
                    }
                });
                if !ok || !result.is_zero() {
                    return Err("積の二色分解で未確認".into());
                }
            }
        }
    }
    Ok(())
}
