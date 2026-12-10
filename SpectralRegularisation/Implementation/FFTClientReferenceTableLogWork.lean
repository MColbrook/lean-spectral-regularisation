module

/- Logarithmic clocks for the actual FFT reference table programs.
The original rectangular and identity-minus arithmetic is preserved.
Their existing checked arithmetic bounds are reused with zero proof credit.
No source-data, trace or domain premise is introduced by these clock bounds. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceScalarLogWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceTableLog
open NLAFFTClientReferenceScalarLog

def entryConstant : ℕ := evaluationConstant+512
def tableConstant : ℕ := entryConstant+evaluationConstant+128
def kTableConstant : ℕ := tableConstant+68
def ksMatrixConstant : ℕ := kTableConstant+112

theorem entry_clock_bound (radix n : ℕ) :
    NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n ≤ entryConstant*degreeWeight n := by
  have he := evaluation_clock_bound radix n
  have hd := degree_le_weight n
  change NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+40*n+66*(n+1)+183 ≤
    (evaluationConstant+512)*degreeWeight n
  nlinarith only [he,hd,Nat.zero_le n]

theorem coarse_table_clock (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilTableProgram.clock radix n k ≤
      (k+1)^2*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+
        NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+128*(n+2)) := by
  unfold NLAFFTClientReferenceCauchyPencilTableProgram.clock
  nlinarith [Nat.zero_le (k*k*NLAFFTClientScalarCauchyEvaluationRoot.clock radix n),
    Nat.zero_le (k*NLAFFTClientScalarCauchyEvaluationRoot.clock radix n),
    Nat.zero_le (k*NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n),
    Nat.zero_le (k*k*n),Nat.zero_le (k*n)]

theorem table_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilTableProgram.clock radix n k ≤
      tableConstant*(k+1)^2*degreeWeight n := by
  have he := entry_clock_bound radix n
  have hs := evaluation_clock_bound radix n
  have hd := degree_le_weight n
  have hsum : NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+
      NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+128*(n+2) ≤
      tableConstant*degreeWeight n := by
    unfold tableConstant
    nlinarith only [he,hs,hd]
  calc
    _ ≤ (k+1)^2*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+
        NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+128*(n+2)) := coarse_table_clock radix n k
    _ ≤ (k+1)^2*(tableConstant*degreeWeight n) := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

theorem one_le_factor_weight (n k : ℕ) : 1 ≤ (k+1)^2*degreeWeight n := by
  have hk : 1 ≤ (k+1)^2 := Nat.one_le_pow 2 _ (by omega)
  simpa only [Nat.one_mul] using Nat.mul_le_mul hk (one_le_weight n)

theorem kTable_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilKTableProgram.clock radix n k ≤
      kTableConstant*(k+1)^2*degreeWeight n := by
  have hp : NLAFFTClientOrdinaryRectangularProductProgram.clock n k ≤ 50*(n+1)*(k+1)^2 := by
    exact_mod_cast NLAFFTClientOrdinaryRectangularProductCaller.clock_real_bound n k
  have hd : n+1 ≤ degreeWeight n := by have h := degree_le_weight n;omega
  have hpD : NLAFFTClientOrdinaryRectangularProductProgram.clock n k ≤
      50*(k+1)^2*degreeWeight n := by
    apply hp.trans
    nlinarith only [Nat.mul_le_mul_right (50*(k+1)^2) hd]
  have ht := table_clock_bound radix n k
  have hone := one_le_factor_weight n k
  change NLAFFTClientOrdinaryRectangularProductProgram.clock n k+
    NLAFFTClientReferenceCauchyPencilTableProgram.clock radix n k+17 ≤
      (tableConstant+68)*(k+1)^2*degreeWeight n
  nlinarith only [hpD,ht,hone]

theorem ksMatrix_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilKSMatrixProgram.clock radix n k ≤
      ksMatrixConstant*(k+1)^2*degreeWeight n := by
  have hb : NLAFFTClientBatchIdentityMinusProgram.clock (NLAReferenceCauchyPencilLayout.samples n) k ≤
      100*((n+1)+1)*(k+1)^2 := by
    simpa only [NLAReferenceCauchyPencilLayout.samples] using
      (show NLAFFTClientBatchIdentityMinusProgram.clock (NLAReferenceCauchyPencilLayout.samples n) k ≤
        100*(NLAReferenceCauchyPencilLayout.samples n+1)*(k+1)^2 by
        exact_mod_cast NLAFFTClientBatchIdentityMinusCaller.clock_real_bound
          (NLAReferenceCauchyPencilLayout.samples n) k)
  have hd := degree_le_weight n
  have hbD : NLAFFTClientBatchIdentityMinusProgram.clock (NLAReferenceCauchyPencilLayout.samples n) k ≤
      100*(k+1)^2*degreeWeight n := by
    apply hb.trans
    nlinarith only [Nat.mul_le_mul_right (100*(k+1)^2) hd]
  have ht := kTable_clock_bound radix n k
  have hone := one_le_factor_weight n k
  change NLAFFTClientReferenceCauchyPencilKTableProgram.clock radix n k+
    NLAFFTClientBatchIdentityMinusProgram.clock (NLAReferenceCauchyPencilLayout.samples n) k+11 ≤
      (kTableConstant+112)*(k+1)^2*degreeWeight n
  nlinarith only [hbD,ht,hone]

end NLAFFTClientReferenceTableLog
