module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorFramesWork; original source SHA256
6ad388d55befb1c3624c4380e25ad93d264bc5d1713b20830853ae9a790d23eb. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorGeometryWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorFrames
open NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryCofactorGeometry

theorem base_le_smallEnd (radix n k count B : ℕ) : B ≤ smallEnd radix n k count B := by
  have h:=tableEnd_ge_base radix n k count B
  unfold smallEnd
  omega

theorem smallEnd_le_cofactorEnd (radix n k count B : ℕ) :
    smallEnd radix n k count B ≤ cofactorEnd radix n k count B :=
  NLASelectedCofactorBatchLayout.finalEnd_ge_output count k (smallEnd radix n k count B)

theorem cofactorEnd_le_final (onLeft : Bool) (radix n k count B : ℕ) :
    cofactorEnd radix n k count B ≤ finalEnd onLeft radix n k count B := by
  cases onLeft <;> simp [finalEnd]

theorem p0_end_before_smallEnd (radix n k count B : ℕ) :
    p0Base n k count (productEnd n k B)+2*count ≤ smallEnd radix n k count B := by
  exact (p0End_before_tableEnd radix n k count B).trans (by unfold smallEnd;omega)

theorem product_end_before_smallEnd (radix n k count B : ℕ) :
    B+2*k*n ≤ smallEnd radix n k count B := by
  exact (tableEnd_ge_productEnd radix n k count B).trans (by unfold smallEnd;omega)

theorem readComplex_before (memory original : ℕ→ℝ) (base width bound index : ℕ)
    (hEnd : base+2*width ≤ bound) (hIndex : index<width)
    (hm : ∀x,x<bound → memory x=original x) :
    readComplex memory base index=readComplex original base index := by
  apply Complex.ext
  · change memory (base+2*index)=original (base+2*index)
    apply hm
    omega
  · change memory (base+2*index+1)=original (base+2*index+1)
    apply hm
    omega

theorem table_index_lt (k count node row col : ℕ) (hn : node<count) (hr : row<k) (hc : col<k) :
    NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col node<count*k*k := by
  have hrow:=NLASelectedCofactorBatchMeaning.flat_index_lt k ⟨row,hr⟩ ⟨col,hc⟩
  have hnode:=Nat.mul_le_mul_right (k*k) (Nat.succ_le_of_lt hn)
  unfold NLAReferenceCauchyPencilEntry.matrixEntryIndex
  nlinarith

theorem product_index_lt (onLeft : Bool) (n k row col : ℕ)
    (hr : row<NLAFFTClientResolventQueryProductProgram.productRows onLeft n k)
    (hc : col<NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) :
    row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col<k*n := by
  cases onLeft <;>
    simp only [NLAFFTClientResolventQueryProductProgram.productRows,NLAFFTClientResolventQueryProductProgram.productCols,
      Bool.false_eq_true,ite_false,ite_true] at *
  · have h:=Nat.mul_le_mul_right k (Nat.succ_le_of_lt hr)
    nlinarith
  · have h:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
    nlinarith

end NLAFFTClientResolventQueryCofactorFrames
