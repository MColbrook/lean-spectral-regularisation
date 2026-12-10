module

/- Attributed source port of BatchedGeneralQRemainderSourceWork; original pinned source SHA256 4e3a2742562363a4fcd03b40a9019796ee37fdebe14346941a1509bf72b2e239. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSourceWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderSource
open Polynomial NLANewtonReciprocal NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientExecution

theorem stored_quotient (L : Layout) (Q : ℂ[X]) (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (initial memory : ℕ → ℝ) (source : ℕ)
    (hWords : ∀ col : Fin L.rhs,∀ k<NLABatchedGeneralQOrderLift.quotientCount L.n,
      NLAPolynomialDegree.readComplex memory source (col.val*NLABatchedGeneralQOrderLift.quotientCount L.n+k)=
        (resultPolynomial L Q initial col).coeff k) (col : Fin L.rhs) :
    rowPolynomial memory source (NLABatchedGeneralQOrderLift.quotientCount L.n) col.val=
      resultPolynomial L Q initial col := by
  apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words memory source _ col.val _
  · exact NLAFFTClientBatchedGeneralQRemainderAlgebra.weighted_quotient_degree L.n Q
      (fun a : Fin L.width=>rowPolynomial initial L.usource L.n a.val)
      (fun a : Fin L.width=>rowPolynomial initial L.vsource L.n a.val)
      (fun j : Fin L.rhs=>rowPolynomial initial L.wsource L.n j.val) hQ hDegree
        (fun _=>row_degree _ _ _ _) (fun _=>row_degree _ _ _ _) (fun _=>row_degree _ _ _ _) col
  · exact hWords col

theorem stored_prefix (memory : ℕ → ℝ) (base count row : ℕ) (p : ℂ[X])
    (hWords : ∀ k<count,NLAPolynomialDegree.readComplex memory base (row*count+k)=p.coeff k) :
    rowPolynomial memory base count row=truncate count p := by
  apply NLAFFTClientBatchedGeneralQQuotientSource.row_eq_of_words memory base count row _ (truncate_degree _ _)
  intro k hk
  rw [truncate_coeff_below count p k hk]
  exact hWords k hk

theorem modulus_source (n N source : ℕ) (memory : ℕ → ℝ) (Q : ℂ[X])
    (hDegree : Q.degree<((n+1:ℕ):WithBot ℕ))
    (hWords : ∀ k<n+1,NLAPolynomialDegree.readComplex memory source k=Q.coeff k) :
    rowPolynomial memory source (min (n+1) N) 0=truncate N Q := by
  apply Polynomial.ext
  intro k
  by_cases hk : k<min (n+1) N
  · have hSource : k<n+1:=(lt_min_iff.mp hk).1
    have hN : k<N:=(lt_min_iff.mp hk).2
    rw [row_coefficient memory source (min (n+1) N) 0 k hk,truncate_coeff_below N Q k hN]
    simpa only [Nat.zero_mul,Nat.zero_add] using hWords k hSource
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((row_degree memory source (min (n+1) N) 0).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk))]
    by_cases hN : k<N
    · have hs : n+1≤k := by omega
      rw [truncate_coeff_below N Q k hN,Polynomial.coeff_eq_zero_of_degree_lt
        (hDegree.trans_le (by exact_mod_cast hs))]
    · rw [truncate_coeff_above N Q k (by omega)]

end NLAFFTClientBatchedGeneralQRemainderSource
