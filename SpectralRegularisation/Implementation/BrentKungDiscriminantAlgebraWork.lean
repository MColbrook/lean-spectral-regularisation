module

public import SpectralRegularisation.Implementation.BrentKungPencilAlgebraWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantAlgebra
open Polynomial NLAGcdPencilReduction NLACriticalResultant

/-- The two all-parameter identities below are obtained from the actual two
resultant executions in the final array endpoint. This local algebra exposes
their precise nominal-degree convention and one parameter-independent scale. -/
theorem original_scale_from_resultants (p q g1 g2 : Polynomial ℂ) (hp : p.Monic)
 (hsep : p.Separable) (hq : q≠0) (hStrict : q.natDegree<p.natDegree)
 (c1 c2 : ℂ) (hc1 : c1≠0) (hc2 : c2≠0)
 (hR1 : ∀ t,Polynomial.resultant (criticalPolynomial (movingNumerator p q) (movingDenominator p q))
   (pencil (movingNumerator p q) (movingDenominator p q) t)
   (criticalPolynomial (movingNumerator p q) (movingDenominator p q)).natDegree
   (movingNumerator p q).natDegree=c1*g1.eval t)
 (hR2 : ∀ t,Polynomial.resultant (stationaryFactor p q)
   (pencil (movingNumerator p q) (movingDenominator p q) t)
   (stationaryFactor p q).natDegree (movingNumerator p q).natDegree=c2*g2.eval t) :
 ∃ c≠0,∀ t,(p-C t*q).discr=c*(g1*g2^2).eval t := by
 have hh:=stationaryFactor_monic p q hp.ne_zero
 have hhd:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero (stationaryFactor p q) hh
   (stationaryFactor_separable p q hsep)
 obtain ⟨c,hc,he⟩:=NLABrentKungPencilAlgebra.product_discriminant_scale
   (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q) g1 g2 hh
   (movingNumerator_monic p q hp) (reduced_natDegree_lt p q hp.ne_zero hq hStrict)
   (reduced_pair_coprime p q hq) hhd c1 c2 hc1 hc2 hR1 hR2
 refine ⟨c,hc,?_⟩
 intro t
 simpa only [stationary_mul_movingNumerator p q hp.ne_zero,stationary_mul_movingDenominator p q hp.ne_zero] using he t

theorem scaled_discriminant_nonzero (p q g : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable)
 (c : ℂ) (hIdentity : ∀ t,(p-C t*q).discr=c*g.eval t) : g.eval 0≠0 ∧ g≠0 := by
 have h0:=NLABrentKungPencilAlgebra.value_zero_nonzero p q g hp hsep c hIdentity
 refine ⟨h0,?_⟩
 intro hg;apply h0;simp only [hg,Polynomial.eval_zero]

theorem scaled_discriminant_degree (p q g : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable)
 (hStrict : q.natDegree<p.natDegree) (c : ℂ) (hc : c≠0)
 (hIdentity : ∀ t,(p-C t*q).discr=c*g.eval t) : g.natDegree≤2*p.natDegree-2 := by
 have hg:=(scaled_discriminant_nonzero p q g hp hsep c hIdentity).2
 have hActual : ∀ t,(C c*g).eval t=(p-C t*q).discr := by
   intro t;rw [eval_mul,eval_C];exact (hIdentity t).symm
 have hd:=NLAParameterDiscriminantDegree.actual_discriminant_natDegree p q (C c*g) hp hStrict hActual
 rwa [natDegree_mul (C_ne_zero.mpr hc) hg,natDegree_C,zero_add] at hd

/-- Actual returned resultant counts suffice for a linear product layout;
there is no assumed minimal output count or leading-coefficient oracle. -/
theorem product_capacity_bound (n dh df dw N1 N2 : ℕ) (hSplit : dh+df=n) (hdf : 0<df)
 (hCritical : dw≤2*df-2) (h1 : N1≤dw+1) (h2 : N2≤dh+1) :
 N1+2*N2+1≤2*n+2 := by omega

end NLABrentKungDiscriminantAlgebra
