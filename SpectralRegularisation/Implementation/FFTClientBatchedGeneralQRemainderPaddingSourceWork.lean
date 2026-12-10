module

/- Attributed source port of BatchedGeneralQRemainderPaddingSourceWork; original pinned source SHA256 d200a3f8faa477d4876f918e81ba0b525b97fec30602bf5a4bdc2bded45e6abe. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPrefixWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderProductSourceWork

@[expose] public section

/-! The genuine quotient postcondition and ordinary raw input words imply
the precise polynomial views consumed by the executed product suffix. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderPaddingSource
open Polynomial NLANewtonReciprocal NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderProductSource

theorem right_rows (L : Layout) (qbase : ℕ) (initial before after : ℕ → ℝ)
    (hPrefix : ∀ z,z<L.base → before z=initial z)
    (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base)
    (hRows : Rows after (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial before L.wsource L.n row)) :
    Rows after (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial initial L.wsource L.n row) := by
  intro row hr k hk
  have hv:=hRows row hr k hk
  dsimp only at hv
  rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix initial before L.wsource L.rhs L.n row
    L.base hPrefix hWS hr] at hv
  exact hv

theorem modulus_rows (L : Layout) (qbase : ℕ) (Q : ℂ[X]) (before after : ℕ → ℝ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (hWords : ∀ k<L.n+1,NLAPolynomialDegree.readComplex before L.qsource k=Q.coeff k)
    (hRows : Rows after (paddedModulus L qbase) 1 (count L)
      (fun row=>rowPolynomial before L.qsource (modulusCount L) row)) :
    Rows after (paddedModulus L qbase) 1 (count L) (fun _=>Q) := by
  have hDeg : Q.degree<((L.n+1:ℕ):WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self L.n
  have hSource:=NLAFFTClientBatchedGeneralQRemainderSource.modulus_source L.n (count L) L.qsource before Q hDeg hWords
  intro row hr k hk
  have he : row=0:=by omega
  subst row
  have hv:=hRows 0 (by decide) k hk
  change NLAPolynomialDegree.readComplex after (paddedModulus L qbase) (0*count L+k)=
    (rowPolynomial before L.qsource (min (L.n+1) (count L)) 0).coeff k at hv
  rw [hSource,truncate_coeff_below _ _ k hk] at hv
  exact hv

theorem quotient_rows (L : Layout) (qbase : ℕ) (Q : ℂ[X]) (initial before after : ℕ → ℝ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (hWords : ∀ row : Fin L.rhs,∀ k<quotientCount L,
      NLAPolynomialDegree.readComplex before qbase (row.val*quotientCount L+k)=
        (NLAFFTClientBatchedGeneralQQuotientExecution.resultPolynomial L Q initial row).coeff k)
    (hRows : Rows after (paddedQuotient L qbase) L.rhs (count L)
      (fun row=>rowPolynomial before qbase (quotientCount L) row)) :
    Rows after (paddedQuotient L qbase) L.rhs (count L) (quotientPolynomial L Q initial) := by
  intro row hr k hk
  have hv:=hRows row hr k hk
  dsimp only at hv
  have hSource:=NLAFFTClientBatchedGeneralQRemainderSource.stored_quotient L Q hQ hDegree initial before qbase hWords ⟨row,hr⟩
  change rowPolynomial before qbase (quotientCount L) row=quotientPolynomial L Q initial row at hSource
  rw [hSource] at hv
  exact hv

theorem result_degree (L : Layout) (Q : ℂ[X]) (initial : ℕ → ℝ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n) (row : Fin L.rhs) :
    (remainderPolynomial L Q initial row).degree<(count L:WithBot ℕ) :=
  NLAFFTClientBatchedGeneralQRemainderAlgebra.weighted_remainder_degree L.n Q
    (fun a : Fin L.width=>rowPolynomial initial L.usource L.n a.val)
    (fun a : Fin L.width=>rowPolynomial initial L.vsource L.n a.val)
    (fun j : Fin L.rhs=>rowPolynomial initial L.wsource L.n j.val) hQ hDegree
      (fun _=>row_degree _ _ _ _) row

end NLAFFTClientBatchedGeneralQRemainderPaddingSource
