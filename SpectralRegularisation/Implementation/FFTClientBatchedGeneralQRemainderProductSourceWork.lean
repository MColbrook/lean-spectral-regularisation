module

/- Attributed source port of BatchedGeneralQRemainderProductSourceWork; original pinned source SHA256 7c58512f73bc219496867f24d932b29d41b48d805c4b184ce925366400e15d8a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderSourceWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderSettingsWork

@[expose] public section

/-! Polynomial views of ordinary rows used by the physical remainder
suffix. No execution, prepared product, or time estimate is supplied by
these mathematical identities. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderProductSource
open Polynomial NLANewtonReciprocal NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open scoped BigOperators

def commonPolynomial (L : Layout) (initial : ℕ → ℝ) : ℂ[X] :=
  ∑ a : Fin L.width,rowPolynomial initial L.usource L.n a.val*rowPolynomial initial L.vsource L.n a.val

def quotientPolynomial (L : Layout) (Q : ℂ[X]) (initial : ℕ → ℝ) (row : ℕ) : ℂ[X] :=
  ∑ a : Fin L.width,rowPolynomial initial L.usource L.n a.val*
    ((rowPolynomial initial L.vsource L.n a.val*rowPolynomial initial L.wsource L.n row)/ₘQ)

def remainderPolynomial (L : Layout) (Q : ℂ[X]) (initial : ℕ → ℝ) (row : Fin L.rhs) : ℂ[X] :=
  ∑ a : Fin L.width,rowPolynomial initial L.usource L.n a.val*
    ((rowPolynomial initial L.vsource L.n a.val*rowPolynomial initial L.wsource L.n row.val)%ₘQ)

theorem rows_polynomial (memory : ℕ → ℝ) (base rows N : ℕ) (p : ℕ → ℂ[X])
    (hRows : Rows memory base rows N p) (row : ℕ) (hr : row<rows) :
    rowPolynomial memory base N row=truncate N (p row) :=
  NLAFFTClientBatchedGeneralQRemainderSource.stored_prefix memory base N row (p row) (hRows row hr)

theorem common_source (L : Layout) (qbase : ℕ) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z,z<L.base → memory z=initial z)
    (hUS : L.usource+2*(L.width*L.n) ≤ L.base) (hVS : L.vsource+2*(L.width*L.n) ≤ L.base) :
    NLAFFTClientBatchedScalarColumnProductData.productPolynomial (commonLayout L qbase) memory 0=
      commonPolynomial L initial := by
  dsimp only [NLAFFTClientBatchedScalarColumnProductData.productPolynomial,commonLayout,commonPolynomial]
  simp only [Nat.zero_mul,Nat.zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun a=>
    rowPolynomial initial L.usource L.n a*rowPolynomial initial L.vsource L.n a) L.width]
  apply Finset.sum_congr rfl
  intro a ha
  have hlt:=Finset.mem_range.mp ha
  rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.usource L.width L.n a L.base hPrefix hUS hlt,
    NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.vsource L.width L.n a L.base hPrefix hVS hlt]

theorem first_source (L : Layout) (qbase : ℕ) (initial memory : ℕ → ℝ)
    (hW : Rows memory (paddedRight L qbase) L.rhs (count L)
      (fun row=>rowPolynomial initial L.wsource L.n row))
    (hG : Rows memory (commonBase L qbase) 1 (count L) (fun _=>commonPolynomial L initial))
    (row : Fin L.rhs) :
    NLAFFTClientBatchedScalarColumnProductData.productPolynomial (firstLayout L qbase) memory row.val=
      truncate (count L) (rowPolynomial initial L.wsource L.n row.val)*
        truncate (count L) (commonPolynomial L initial) := by
  simp only [NLAFFTClientBatchedScalarColumnProductData.productPolynomial,firstLayout,Finset.sum_range_one,
    Nat.mul_one,Nat.add_zero]
  rw [rows_polynomial memory _ _ _ _ hW row.val row.isLt,
    rows_polynomial memory _ _ _ _ hG 0 (by decide)]

theorem second_source (L : Layout) (qbase : ℕ) (Q : ℂ[X]) (initial memory : ℕ → ℝ)
    (hT : Rows memory (paddedQuotient L qbase) L.rhs (count L)
      (quotientPolynomial L Q initial))
    (hQ : Rows memory (paddedModulus L qbase) 1 (count L) (fun _=>Q))
    (row : Fin L.rhs) :
    NLAFFTClientBatchedScalarColumnProductData.productPolynomial (secondLayout L qbase) memory row.val=
      truncate (count L) (NLAFFTClientBatchedGeneralQQuotientExecution.resultPolynomial L Q initial row)*
        truncate (count L) Q := by
  simp only [NLAFFTClientBatchedScalarColumnProductData.productPolynomial,secondLayout,Finset.sum_range_one,
    Nat.mul_one,Nat.add_zero]
  rw [rows_polynomial memory _ _ _ _ hT row.val row.isLt,
    rows_polynomial memory _ _ _ _ hQ 0 (by decide)]
  rfl

theorem coefficient_identity (L : Layout) (Q : ℂ[X]) (initial : ℕ → ℝ) (row : Fin L.rhs)
    (k : ℕ) (hk : k<count L) :
    (truncate (count L) (rowPolynomial initial L.wsource L.n row.val)*
      truncate (count L) (commonPolynomial L initial)).coeff k-
      (truncate (count L) (NLAFFTClientBatchedGeneralQQuotientExecution.resultPolynomial L Q initial row)*
        truncate (count L) Q).coeff k=(remainderPolynomial L Q initial row).coeff k := by
  have h:=congrArg (fun p : ℂ[X]=>p.coeff k)
    (NLAFFTClientBatchedGeneralQRemainderAlgebra.remainder_from_low_products (count L) Q
      (fun a : Fin L.width=>rowPolynomial initial L.usource L.n a.val)
      (fun a : Fin L.width=>rowPolynomial initial L.vsource L.n a.val)
      (fun j : Fin L.rhs=>rowPolynomial initial L.wsource L.n j.val) row)
  simp only [Polynomial.coeff_sub,truncate_coeff_below _ _ k hk] at h
  rw [mul_comm (truncate (count L) (rowPolynomial initial L.wsource L.n row.val)),
    mul_comm (truncate (count L) (NLAFFTClientBatchedGeneralQQuotientExecution.resultPolynomial L Q initial row))]
  exact h

end NLAFFTClientBatchedGeneralQRemainderProductSource
