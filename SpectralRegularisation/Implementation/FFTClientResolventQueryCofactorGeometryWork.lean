module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorGeometryWork; original source SHA256
f4ba04df81cdfe210ac1099b45ea6c385e490067be39c57edc1d73fddd02bee8. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallFramesWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchLayoutWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorGeometry
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames

def smallEnd (radix n k count B : ℕ) : ℕ := tableEnd radix n k count B+2*count

def cofactorEnd (radix n k count B : ℕ) : ℕ :=
  NLASelectedCofactorBatchLayout.finalEnd count k (smallEnd radix n k count B)

def vectorBase (onLeft : Bool) (radix n k count B : ℕ) : ℕ :=
  if onLeft then cofactorEnd radix n k count B else smallEnd radix n k count B

def vectorEnd (onLeft : Bool) (radix n k count B : ℕ) : ℕ :=
  if onLeft then cofactorEnd radix n k count B+2*count*k
    else NLASelectedCofactorBatchLayout.workBase count k (smallEnd radix n k count B)

def finalEnd (onLeft : Bool) (radix n k count B : ℕ) : ℕ :=
  if onLeft then cofactorEnd radix n k count B+2*count*k else cofactorEnd radix n k count B

theorem table_before_cofactor (radix n k count B : ℕ) :
    productEnd n k B+2*count*k*k≤smallEnd radix n k count B := by
  have h:=NLAFFTClientResolventQuerySmallFrames.tableEnd_gap radix n k count B
  calc
    productEnd n k B+2*count*k*k≤productEnd n k B+2*(count+1)*k*k := by gcongr <;> omega
    _≤tableEnd radix n k count B := h
    _≤smallEnd radix n k count B := by unfold smallEnd;omega

theorem transpose_separate (radix n k count B : ℕ) :
    NLAOrdinaryRectangularTransposeData.Separated count k
      (smallEnd radix n k count B) (cofactorEnd radix n k count B) := by
  right
  simp only [cofactorEnd,NLASelectedCofactorBatchLayout.finalEnd,
    NLASelectedCofactorBatchLayout.vectorEnd_size,NLASelectedCofactorBatchLayout.workBase]
  nlinarith

theorem smallEnd_le_final (onLeft : Bool) (radix n k count B : ℕ) :
    smallEnd radix n k count B≤finalEnd onLeft radix n k count B := by
  have h:=NLASelectedCofactorBatchLayout.finalEnd_ge_output count k (smallEnd radix n k count B)
  cases onLeft <;> simp only [finalEnd,cofactorEnd,Bool.false_eq_true,ite_false,ite_true] <;> omega

end NLAFFTClientResolventQueryCofactorGeometry
