//! Root-only exact classifications, not lemma facts. All matches compare the
//! entire equation, up to a nonzero scalar and moving terms across the equals
//! sign. See docs/TACTICS.md for the three necessity and converse proofs.
mod products;
mod slices;
use crate::{Atom,Poly,Q};
use num_traits::{One,Signed};

/// No public mechanism accepts one of these descriptions as a proof.
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum RangeForm {
    EvenShift { a: Q, b: Q, k: Q, n: u32, roots: Vec<Q> },
    SquareShift { a: Q, b: Q, k: Q, roots: Vec<Q> },
    SlicePair { a: Q, b: Q, k: Q, t: i64, swapped: bool, roots: Vec<Q> },
    Character {a:Q,d:Q,b:Q,c:Q,roots:Vec<Q>},
    Orbit {p:u32,r:u32,a:Q,b:Q,c:Q,d:Q},
    UpperRay { scale: Q, power: u32, shift: Q },
    Multiplier { a: Q, b: Q },
    Idempotent { a: Q },
}
impl RangeForm {
    pub fn name(&self)->&'static str {
        match self {Self::EvenShift{..}=>"even_shift",Self::SquareShift{..}=>"square_shift",Self::SlicePair{..}=>"slice_pair",Self::Character{..}=>"product_character",Self::Orbit{..}=>"product_orbit",Self::UpperRay{..}=>"upper_ray",Self::Multiplier{..}=>"multiplier_group",Self::Idempotent{..}=>"image_retraction"}
    }
}
// A nonconstant odd degree polynomial in the indicated variable only is onto.
fn onto(p:&Poly,i:u32)->bool {
    let mut d=0;
    for (m,_) in p.terms() {match m.factors() {
        []=>{},
        [(Atom::Var(v),e)] if *v==i => d=d.max(*e),
        _=>return false
    }}
    d%2==1
}
// For each nonzero x, P(x,y) has odd degree in y with a single
// nonzero leading coefficient c*x^m. At x=0 no condition is needed.
fn slices(p:&Poly,j:u32)->bool {
    let (mut d,mut count)=(0,0);
    for (m,_) in p.terms() {
        let mut deg=0;
        for (a,e) in m.factors() {
            let Atom::Var(v)=a else {return false};
            if *v==j {deg=*e}
        }
        if deg>d {d=deg;count=1} else if deg==d {count+=1}
    }
    d%2==1 && count==1
}

pub(crate) fn classify(lhs:&Poly,rhs:&Poly)->Option<RangeForm>{
    let diff=lhs.sub(rhs);
    for (m,lambda) in diff.terms(){
        let [(Atom::F(arg),1)]=m.factors() else {continue};
        let right=Poly::f((**arg).clone()).sub(&diff.scale(&lambda.recip()));
        if let Some(form)=even_shift(arg,&right){return Some(form)}
        if let Some(form)=square_shift(arg,&right){return Some(form)}
        if let Some(form)=slices::classify(arg,&right){return Some(form)}
        if let Some(form)=products::classify(arg,&right){return Some(form)}
        for (i,j) in [(0,1),(1,0)]{
            let x=Poly::var(i);
            // g=f/s, s=1/b. Then g(g(P)+A g(x)^n)=g(P)+A x^n.
            // Each image value generates the entire open upper ray;
            // overlapping rays force g(x)^n=x^n and the image is upper.
            for (u,b) in arg.terms(){
                let [(Atom::F(t),1)]=u.factors() else {continue};
                if !slices(t,j){continue}
                let ft=Poly::f((**t).clone());
                let rem=arg.sub(&ft.scale(b));
                let [(v,a)]=rem.terms() else {continue};
                let [(Atom::F(z),n)]=v.factors() else {continue};
                if **z!=x || !a.is_positive() || *n>32 || *n%2!=0 {continue}
                let scale=b.recip();
                let shift=a*scale.clone().pow(*n as i32);
                if right==ft.add(&x.pow(*n).scale(&(&shift*&scale))){
                    return Some(RangeForm::UpperRay{scale,power:*n,shift});
                }
            }
            // X,Y range independently over R. For g=a f:
            // g(X+Xg(Y))=g(X)+bXg(Y), or
            // g(g(X)+Xg(Y))=g(X)+g(XY).
            for (u,c) in right.terms(){
                let [(Atom::F(t),1)]=u.factors() else {continue};
                if !c.is_one() || !onto(t,i){continue}
                let ft=Poly::f((**t).clone());
                for (v,coef) in arg.terms(){
                    for (z,exp) in v.factors(){
                        let Atom::F(w)=z else {continue};
                        if *exp!=1 || !onto(w,j){continue}
                        // Disjoint variables; no degree addition for the same
                        // atom, even for the two-polynomial product.
                        let prod=t.mul(&Poly::f((**w).clone()));
                        let Some((_,lead))=prod.terms().iter().find(|(r,_)|r==v) else {continue};
                        let a=coef/lead;
                        if **arg==t.add(&prod.scale(&a)){
                            let rem=right.sub(&ft);
                            if let Some((_,r))=rem.terms().iter().find(|(m,_)|m==v){
                                let b=r/lead;
                                if rem==prod.scale(&b){return Some(RangeForm::Multiplier{a,b})}
                            }
                        }
                        if **arg==ft.add(&prod).scale(&a) && right==ft.add(&Poly::f(t.mul(w))){
                            return Some(RangeForm::Idempotent{a})
                        }
                    }
                }
            }
        }
    }
    None
}


// f(P+a f(k Q²)) = f(P)+b Q f(Q). P,Q are independent and onto.
// Match all terms. The degree and length caps bound the cost of squaring.
fn square_shift(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 33 || right.terms().len() > 33 { return None; }
    for (m, a) in arg.terms() {
        let [(Atom::F(z), 1)] = m.factors() else { continue };
        let p = arg.sub(&Poly::f((**z).clone()).scale(a));
        for (i,j) in [(0,1),(1,0)] {
            if !onto(&p,i) { continue; }
            let r = right.sub(&Poly::f(p.clone()));
            for (v, _) in r.terms().iter().take(1) {
                for (atom, _) in v.factors() {
                    let Atom::F(u) = atom else { continue };
                    if !onto(u,j) || u.terms().len()>32 ||
                       u.terms().iter().any(|(w,_)| w.degree()>64) { continue; }
                    let u2 = u.pow(2);
                    let k = z.leading_coeff()? / u2.leading_coeff()?;
                    let prod = u.mul(&Poly::f((**u).clone()));
                    let b = r.leading_coeff()? / prod.leading_coeff()?;
                    if **z == u2.scale(&k) && r == prod.scale(&b) {
                        let roots = vec![crate::poly::q(0), &b/(a*&k)];
                        return Some(RangeForm::SquareShift { a:a.clone(), b, k, roots });
                    }
                }
            }
        }
    }
    None
}

// f(P+a f(Q)^n)=f(P)+b f(k Q^n); see docs/TACTICS.md.
// Resource bounds below limit expansion only, not the theorem.
fn even_shift(arg: &Poly, right: &Poly) -> Option<RangeForm> {
    if arg.terms().len() > 33 { return None; }
    for (mon, a) in arg.terms() {
        let [(Atom::F(u), n)] = mon.factors() else { continue };
        if !(2..=16).contains(n) || n % 2 != 0 || u.terms().len() > 16 { continue; }
        let p = arg.sub(&Poly::f((**u).clone()).pow(*n).scale(a));
        if !((onto(&p,0) && onto(u,1)) || (onto(&p,1) && onto(u,0))) { continue; }
        if u.terms().iter().any(|(m,_)| m.degree() > 32) { continue; }
        let rem = right.sub(&Poly::f(p));
        let [(m,b)] = rem.terms() else { continue };
        let [(Atom::F(z),1)] = m.factors() else { continue };
        let power = u.pow(*n);
        let k = z.leading_coeff()? / power.leading_coeff()?;
        if **z != power.scale(&k) { continue; }
        let ratio = b * &k / a;
        let mut roots = vec![crate::poly::q(0)];
        if ratio.is_positive() {
            let c = Q::new(ratio.numer().nth_root(*n), ratio.denom().nth_root(*n));
            if c.pow(*n as i32) != ratio { return None; }
            roots.extend([c.clone(), -c]);
        }
        return Some(RangeForm::EvenShift { a:a.clone(), b:b.clone(), k, n:*n, roots });
    }
    None
}
