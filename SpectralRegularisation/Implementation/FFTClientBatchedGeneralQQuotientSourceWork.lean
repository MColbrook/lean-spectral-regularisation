module

/- Attributed source port of BatchedGeneralQQuotientSourceWork; original pinned source SHA256 d8e5b52afc2f613109581dbe8e4259dc4bd3c4b9548d7ee0b437198946226a83. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientSource
open Polynomial NLANewtonReciprocal NLABatchedModularReversal
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQLiftAlgebra NLAFFTClientBatchedGeneralQQuotientAlgebra
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreHalfSwapCoefficient
open scoped BigOperators

theorem row_eq_of_words (memory : ℕ → ℝ) (base count row : ℕ) (p : ℂ[X])
    (hp : p.degree<(count:WithBot ℕ))
    (h : ∀ k<count,NLAPolynomialDegree.readComplex memory base (row*count+k)=p.coeff k) :
    rowPolynomial memory base count row=p := by
  apply Polynomial.ext
  intro k
  by_cases hk : k<count
  · rw [row_coefficient memory base count row k hk]
    exact h k hk
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((row_degree memory base count row).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk)),
      Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast Nat.le_of_not_gt hk))]

theorem quotient_source (L : Layout) (Q : ℂ[X]) (U V : Fin L.width → ℂ[X])
    (W : Fin L.rhs → ℂ[X]) (hn : 2≤L.n) (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (hU : ∀ a,(U a).degree<(L.n:WithBot ℕ))
    (hV : ∀ a,(V a).degree<(L.n:WithBot ℕ)) (hW : ∀ j,(W j).degree<(L.n:WithBot ℕ))
    (memory : ℕ → ℝ)
    (u : ∀ a : Fin L.width,∀ k<L.n,
      NLAPolynomialDegree.readComplex memory (liftLayout L).weights (a.val*L.n+k)=
        ((U a).reflect (L.n-1)).coeff k)
    (v : ∀ a : Fin L.width,∀ k<L.n-1,
      NLAPolynomialDegree.readComplex memory (liftLayout L).left (a.val*(L.n-1)+k)=
        (preparedLeft L.n Q (V a)).coeff k)
    (w : ∀ j : Fin L.rhs,∀ k<L.n,
      NLAPolynomialDegree.readComplex memory (liftLayout L).right (j.val*L.n+k)=
        ((W j).reflect (L.n-1)).coeff k)
    (j : Fin L.rhs) :
    quotientModel (liftLayout L) memory j=∑ a,U a*((V a*W j)/ₘQ) := by
  have hu : ∀ a : Fin L.width,
      rowPolynomial memory (liftLayout L).weights L.n a.val=(U a).reflect (L.n-1) := by
    intro a
    exact row_eq_of_words memory _ _ _ _
      (NLANewtonDivisionAlgebra.reflect_support L.n (U a) (by omega) (hU a)) (u a)
  have hv : ∀ a : Fin L.width,
      rowPolynomial memory (liftLayout L).left (L.n-1) a.val=preparedLeft L.n Q (V a) := by
    intro a
    exact row_eq_of_words memory _ _ _ _ (truncate_degree _ _) (v a)
  have hw : rowPolynomial memory (liftLayout L).right L.n j.val=(W j).reflect (L.n-1) :=
    row_eq_of_words memory _ _ _ _
      (NLANewtonDivisionAlgebra.reflect_support L.n (W j) (by omega) (hW j)) (w j)
  have hLow : lowSum (liftLayout L) memory j=preparedSum L.n Q U V W j := by
    change (∑ a : Fin L.width,rowPolynomial memory (liftLayout L).weights L.n a.val*
      ((rowPolynomial memory (liftLayout L).left (L.n-1) a.val*
        rowPolynomial memory (liftLayout L).right L.n j.val)%ₘX^(L.n-1)))=_
    dsimp only [preparedSum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hu a,hv a,hw]
    rfl
  change (truncate (NLABatchedGeneralQOrderLift.quotientCount L.n)
    (lowSum (liftLayout L) memory j)).reflect (NLABatchedGeneralQOrderLift.quotientCount L.n-1)=_
  rw [hLow]
  exact weighted_quotient_eq L.n hn Q U V W hQ hDegree hU hV hW j

end NLAFFTClientBatchedGeneralQQuotientSource
