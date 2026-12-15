//! Existential witnesses from arbitrary valuations trivial on Q. Assign
//! independent weights -1,0,1 to a transcendence basis; the least weight
//! of a monomial gives a valuation on the rational function field (the
//! product of the initial forms is nonzero). Extend it to the algebraic
//! extension R by the valuation extension theorem. Values remain rational:
//! in a minimal polynomial at least two terms have the least value.
//! Different affine rows recover independent choices on continuum many basis
//! elements by testing one sign of their absolute values. Thus finite
//! piecewise polynomial functions cannot exhaust the solutions.
use crate::{poly::q, Atom, Poly};

// At most 2 in each variable: comparisons of term values, including zero,
// can change only at axes or |v(y)/v(x)| = 1/2,1,2. Take all faces and
// intervening cones. Sign of the real number is unrelated to its weight.
fn samples() -> impl Iterator<Item = [i32; 2]> {
    [[0, 0], [1, 0], [0, 1], [1, 1], [1, -1]]
        .into_iter()
        .chain([[-1, 0], [0, -1], [-1, 1], [-1, -1]])
        .chain(
            [(3, 1), (2, 1), (3, 2), (2, 3), (1, 2), (1, 3)]
                .into_iter()
                .flat_map(|(a, b)| [[a, b], [a, -b], [-a, b], [-a, -b]]),
        )
}
pub(crate) fn verify(lhs: &Poly, rhs: &Poly, r: &[(i8, i8); 3]) -> Result<(), String> {
    if r[0] == r[1] && r[1] == r[2] {
        return Err("自由度なし".into());
    }
    let diff = lhs.sub(rhs);
    for w in samples() {
        for sx in [1, 0] {
            for sy in [1, 0] {
                if sx == 0 && w[0] != 0 || sy == 0 && w[1] != 0 {
                    continue;
                }
                let mut ok = true;
                let result = diff.transform(&mut |atom| match atom {
                    Atom::Var(i @ 0..=1) => Poly::var(i).scale(&q([sx, sy][i as usize])),
                    Atom::F(t) => {
                        if t.is_zero() {
                            return Poly::int(r[2].1 as i64);
                        }
                        let mut min = i32::MAX;
                        let mut tie = false;

                        for (m, _) in t.terms() {
                            let mut v = 0;
                            for (a, n) in m.factors() {
                                match a {
                                    Atom::Var(i @ 0..=1) if *n <= 2 => {
                                        v += w[*i as usize] * (*n as i32)
                                    }
                                    _ => {
                                        ok = false;
                                        return Poly::zero();
                                    }
                                }
                            }
                            if v < min {
                                min = v;
                                tie = false
                            } else if v == min {
                                tie = true
                            }
                        }
                        // A tie can raise the valuation, even to infinity
                        // (argument zero). Accept only a common affine formula.
                        let idx = (min.signum() + 1) as usize;
                        let (m, b) = r[idx];
                        if tie && r[idx..].iter().any(|&p| p != (m, b)) {
                            ok = false;
                        }
                        t.scale(&q(m as i64)).add(&Poly::int(b as i64))
                    }
                    _ => {
                        ok = false;
                        Poly::zero()
                    }
                });
                if !ok || !result.is_zero() {
                    return Err("付値の層で不一致または未確定".into());
                }
            }
        }
    }
    Ok(())
}

// Rows for v<0, v=0 and v>0, each with two slopes (+,-) and one
// intercept. At t=0 the last intercept applies. Sign and valuation
// must NOT be identified: a nonarchimedean place need not be ordered.
// Recover independent choices on a transcendence basis by evaluating
// at either +|b| or -|b|, whichever has distinct affine formulas.
pub(crate) fn signed(lhs: &Poly, rhs: &Poly, rows: &[[i8; 3]; 3]) -> Result<(), String> {
    use num_traits::Signed;
    if rows[0] == rows[1] && rows[1] == rows[2] {
        return Err("付値による自由度なし".into());
    }
    let diff = lhs.sub(rhs);
    for w in samples() {
        for sx in [1, -1, 0] {
            for sy in [1, -1, 0] {
                if sx == 0 && w[0] != 0 || sy == 0 && w[1] != 0 {
                    continue;
                }
                let mut ok = true;
                let delta = diff.transform(&mut |atom| match atom {
                    Atom::Var(i @ 0..=1) => Poly::var(i).scale(&q([sx, sy][i as usize])),
                    Atom::F(t) => {
                        if t.is_zero() {
                            return Poly::int(rows[2][2] as i64);
                        }
                        let mut least = i32::MAX;
                        let mut tie = false;
                        let mut signs = [false; 2];
                        for (m, c) in t.terms() {
                            signs[c.is_negative() as usize] = true;
                            let mut v = 0;
                            for (a, n) in m.factors() {
                                match a {
                                    Atom::Var(i @ 0..=1) if *n <= 2 => {
                                        v += w[*i as usize] * (*n as i32)
                                    }
                                    _ => {
                                        ok = false;
                                        return Poly::zero();
                                    }
                                }
                            }
                            if v < least {
                                least = v;
                                tie = false;
                            } else if v == least {
                                tie = true;
                            }
                        }
                        // Both signs are possible if coefficients disagree.
                        // For a tie, check ALL higher levels as well. This
                        // includes the zero argument (last intercept).
                        let lo = (least.signum() + 1) as usize;
                        let hi = if tie { 2 } else { lo };
                        let m = rows[lo][(!signs[0]) as usize];
                        let b = rows[lo][2];
                        for row in &rows[lo..=hi] {
                            if row[2] != b || (signs[0] && row[0] != m) || (signs[1] && row[1] != m)
                            {
                                ok = false;
                            }
                        }
                        t.scale(&q(m as i64)).add(&Poly::int(b as i64))
                    }
                    _ => {
                        ok = false;
                        Poly::zero()
                    }
                });
                if !ok || !delta.is_zero() {
                    return Err("符号付き付値で一致未確認".into());
                }
            }
        }
    }
    Ok(())
}
