module

public import SpectralRegularisation

@[expose] public section

/-! Algebraic bridges for the subsequently executed original-p/q frontend.
The factor/resultant premises in the local product lemma will be discharged
by the actual GCD/division and parameter-resultant calls at its final root. -/
noncomputable section
namespace NLABrentKungPencilAlgebra
open Polynomial NLAGcdPencilReduction NLACriticalResultant NLADiscriminantProduct
open DeterministicSpectralRegularisation

theorem monic_separable_discr_ne_zero (p : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable) :
 p.discr≠0 := by
 by_cases hn : 0<p.natDegree
 · intro hz
   exact ((monic_discriminant_zero_iff_not_separable p hp hn).1 hz) hsep
 · have hnd : p.natDegree=0:=by omega
   have hc : p.coeff 0=1 := by simpa only [Polynomial.Monic,Polynomial.leadingCoeff,hnd] using hp
   have heq : p=1 := by
     ext i
     cases i with
     | zero => simpa using hc
     | succ i => simpa only [Polynomial.coeff_one, Nat.succ_ne_zero, if_false] using
         (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < Nat.succ i))
   rw [heq]
   have hOne : (1 : Polynomial ℂ).discr=1 := by simpa using discr_C (1 : ℂ)
   rw [hOne]
   exact one_ne_zero

theorem denominator_nonzero_iff_gcd_degree_lt (p q : Polynomial ℂ) (hp : p≠0)
 (hDegree : q.natDegree<p.natDegree) : q≠0 ↔ (stationaryFactor p q).natDegree<p.natDegree := by
 constructor
 · intro hq
   exact (Polynomial.natDegree_le_of_dvd (stationaryFactor_dvd_right p q) hq).trans_lt hDegree
 · intro h hq
   subst q
   have hn : (stationaryFactor p 0).natDegree=p.natDegree := by simp [stationaryFactor]
   rw [hn] at h
   exact (Nat.lt_irrefl _) h

theorem reduced_critical_nonzero (p q : Polynomial ℂ) (hp : p≠0) (hq : q≠0)
 (hDegree : q.natDegree<p.natDegree) :
 criticalPolynomial (movingNumerator p q) (movingDenominator p q)≠0 :=
 criticalPolynomial_ne_zero _ _ (reduced_natDegree_lt p q hp hq hDegree) (reduced_pair_coprime p q hq)

theorem product_discriminant_scale (h f v g1 g2 : Polynomial ℂ)
 (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree<f.natDegree) (hCop : IsCoprime f v)
 (hDisc : h.discr≠0) (c1 c2 : ℂ) (hc1 : c1≠0) (hc2 : c2≠0)
 (hR1 : ∀ t,Polynomial.resultant (criticalPolynomial f v) (pencil f v t)
   (criticalPolynomial f v).natDegree f.natDegree=c1*g1.eval t)
 (hR2 : ∀ t,Polynomial.resultant h (pencil f v t) h.natDegree f.natDegree=c2*g2.eval t) :
 ∃ c≠0,∀ t,(h*f-C t*(h*v)).discr=c*(g1*g2^2).eval t := by
 let D:=discriminantScalar f v
 have hD : D≠0:=discriminantScalar_ne_zero f v hCop
 refine ⟨h.discr*c1*c2^2/D,div_ne_zero (mul_ne_zero (mul_ne_zero hDisc hc1) (pow_ne_zero 2 hc2)) hD,?_⟩
 intro t
 have h1 : D*(pencil f v t).discr=c1*g1.eval t := by
   have hx := (criticalValuePolynomial_eval f v (criticalPolynomial f v) hDegree t).symm.trans
     (criticalValuePolynomial_eval_discriminant f v hf hDegree t)
   have hNominal : Polynomial.resultant (criticalPolynomial f v) (pencil f v t)=c1*g1.eval t := by
     change Polynomial.resultant (criticalPolynomial f v) (pencil f v t)
       (criticalPolynomial f v).natDegree (pencil f v t).natDegree=c1*g1.eval t
     rw [pencil_natDegree f v hDegree t]
     exact hR1 t
   exact hx.symm.trans hNominal
 have h2 : Polynomial.resultant h (pencil f v t)=c2*g2.eval t := by
   rw [←monic_resultant_degree_padding h (pencil f v t) hh f.natDegree (pencil_natDegree f v hDegree t).le]
   exact hR2 t
 rw [stationary_moving_discriminant h f v hh hf hDegree t]
 change h.discr*(pencil f v t).discr*(Polynomial.resultant h (pencil f v t))^2=_
 rw [h2,Polynomial.eval_mul,Polynomial.eval_pow,div_mul_eq_mul_div,eq_div_iff hD]
 calc
   h.discr*(pencil f v t).discr*(c2*g2.eval t)^2*D=
     (h.discr*c2^2*(g2.eval t)^2)*(D*(pencil f v t).discr) := by ring
   _=(h.discr*c1*c2^2)*(g1.eval t*(g2.eval t)^2) := by rw [h1];ring

theorem value_zero_nonzero (p q g : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable)
 (c : ℂ) (hIdentity : ∀ t,(p-C t*q).discr=c*g.eval t) : g.eval 0≠0 := by
 have hn:=monic_separable_discr_ne_zero p hp hsep
 intro hz
 apply hn
 simpa only [Polynomial.C_0,zero_mul,sub_zero,hz,mul_zero] using hIdentity 0

theorem zero_denominator_scale (p : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable) :
 ∃ c≠0,∀ t,(p-C t*(0 : Polynomial ℂ)).discr=c*(1 : Polynomial ℂ).eval t := by
 exact ⟨p.discr,monic_separable_discr_ne_zero p hp hsep,by intro t;simp⟩

end NLABrentKungPencilAlgebra
