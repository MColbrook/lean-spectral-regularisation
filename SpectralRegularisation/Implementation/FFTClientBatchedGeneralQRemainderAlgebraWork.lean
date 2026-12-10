module

/- Attributed source port of BatchedGeneralQRemainderAlgebraWork; original pinned source SHA256 3b6f401397252a173633c6b35c5cfa0306d07235c1f904c6e5e417903c4e8814. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientAlgebraWork
public import SpectralRegularisation.Implementation.NewtonDivisionRefinementWork

@[expose] public section

/-! Support and low-product identities used by the executed remainder
suffix. All polynomials here are mathematical views of ordinary words;
these identities alone provide no machine trace or time estimate. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderAlgebra
open Polynomial NLANewtonReciprocal NLAFFTClientBatchedGeneralQQuotientAlgebra
open scoped BigOperators
variable {width rhs : ℕ}

theorem sum_degree_bound (N : ℕ) (f : Fin width → ℂ[X])
    (hf : ∀ a,(f a).degree<(N:WithBot ℕ)) : (∑ a,f a).degree<(N:WithBot ℕ) := by
  have h : ∀ s : Finset (Fin width),(∑ a∈s,f a).degree<(N:WithBot ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hf a) ih)
  exact h Finset.univ

theorem weighted_quotient_degree (n : ℕ) (Q : ℂ[X]) (U V : Fin width → ℂ[X])
    (W : Fin rhs → ℂ[X]) (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ a,(U a).degree<(n:WithBot ℕ)) (hV : ∀ a,(V a).degree<(n:WithBot ℕ))
    (hW : ∀ j,(W j).degree<(n:WithBot ℕ)) (j : Fin rhs) :
    (∑ a,U a*((V a*W j)/ₘQ)).degree<(NLABatchedGeneralQOrderLift.quotientCount n:WithBot ℕ) := by
  by_cases hn : 2≤n
  · rw [←weighted_quotient_eq n hn Q U V W hQ hQn hU hV hW j]
    dsimp only [weightedQuotient]
    exact NLANewtonDivisionAlgebra.reflect_support _ _
      (by dsimp only [NLABatchedGeneralQOrderLift.quotientCount];omega) (truncate_degree _ _)
  by_cases hz : n=0
  · have hv0 : ∀ a,V a=0 := by
      intro a
      apply Polynomial.ext
      intro k
      exact (Polynomial.degree_lt_iff_coeff_zero (V a) 0).mp (by simpa only [hz] using hV a) k (by omega)
    simp [hv0,hz,NLABatchedGeneralQOrderLift.quotientCount]
  have hn1 : n=1:=by omega
  have hdiv : ∀ a,(V a*W j)/ₘQ=0 := by
    intro a
    apply (Polynomial.divByMonic_eq_zero_iff hQ).mpr
    have hp:=product_degree_bound 1 1 (by decide) (by decide) (V a) (W j)
      (by simpa only [hn1] using hV a) (by simpa only [hn1] using hW j)
    rw [Polynomial.degree_eq_natDegree hQ.ne_zero,hQn,hn1]
    simpa using hp
  simp [hdiv,hn1,NLABatchedGeneralQOrderLift.quotientCount]

theorem quotient_prefix_eq (n : ℕ) (Q : ℂ[X]) (U V : Fin width → ℂ[X])
    (W : Fin rhs → ℂ[X]) (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ a,(U a).degree<(n:WithBot ℕ)) (hV : ∀ a,(V a).degree<(n:WithBot ℕ))
    (hW : ∀ j,(W j).degree<(n:WithBot ℕ)) (j : Fin rhs) :
    truncate (NLABatchedGeneralQOrderLift.quotientCount n) (∑ a,U a*((V a*W j)/ₘQ))=
      ∑ a,U a*((V a*W j)/ₘQ) :=
  truncate_eq_self _ _ (weighted_quotient_degree n Q U V W hQ hQn hU hV hW j)

theorem weighted_remainder_degree (n : ℕ) (Q : ℂ[X]) (U V : Fin width → ℂ[X])
    (W : Fin rhs → ℂ[X]) (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ a,(U a).degree<(n:WithBot ℕ)) (j : Fin rhs) :
    (∑ a,U a*((V a*W j)%ₘQ)).degree<((2*n-1:ℕ):WithBot ℕ) := by
  by_cases hn : 0<n
  · apply sum_degree_bound
    intro a
    have hr : ((V a*W j)%ₘQ).degree<(n:WithBot ℕ) := by
      simpa only [Polynomial.degree_eq_natDegree hQ.ne_zero,hQn] using
        Polynomial.degree_modByMonic_lt (V a*W j) hQ
    simpa only [two_mul] using product_degree_bound n n hn hn (U a) _ (hU a) hr
  have hz : n=0:=by omega
  have hu0 : ∀ a,U a=0 := by
    intro a
    apply Polynomial.ext
    intro k
    exact (Polynomial.degree_lt_iff_coeff_zero (U a) 0).mp (by simpa only [hz] using hU a) k (by omega)
  simp [hu0,hz]

theorem remainder_from_low_products (N : ℕ) (Q : ℂ[X]) (U V : Fin width → ℂ[X])
    (W : Fin rhs → ℂ[X]) (j : Fin rhs) :
    truncate N (truncate N (∑ a,U a*V a)*truncate N (W j))-
      truncate N (truncate N Q*truncate N (∑ a,U a*((V a*W j)/ₘQ)))=
        truncate N (∑ a,U a*((V a*W j)%ₘQ)) := by
  rw [←NLANewtonDivisionAlgebra.truncate_product_left,←NLANewtonDivisionRefinement.truncate_product_right,
    ←NLANewtonDivisionAlgebra.truncate_product_left,←NLANewtonDivisionRefinement.truncate_product_right]
  have h:=congrFun (NLABatchedModularReversal.weighted_remainders_from_quotients Q U V W) j
  rw [h]
  exact (Polynomial.sub_modByMonic ((∑ a,U a*V a)*W j)
    (Q*(∑ a,U a*((V a*W j)/ₘQ))) (X^N:ℂ[X])).symm

end NLAFFTClientBatchedGeneralQRemainderAlgebra
