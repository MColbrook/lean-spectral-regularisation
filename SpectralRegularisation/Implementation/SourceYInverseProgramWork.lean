module

public import SpectralRegularisation.Implementation.SourceSavedAdjointPaddingTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceYInverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryLayout NLASourceRecoveryProductCalls

def productData (n w y u v anchor : ℕ) : NLAStoredStructuredProductProgram.Data :=
  ⟨n,w+w,anchor,NLASourceGramLayout.adjointY n w y u v anchor,
    negativeLeft n w y u v anchor,rightProduct n w y u v anchor,
    paddedLeft n w y u v anchor,paddedRight n w y u v anchor,
    NLASourceGramLayout.rightNodes n w y u v anchor,NLASourceGramLayout.leftNodes n w y u v anchor,y⟩

def productArguments : List Assignment := [
  .add 3500 8000 8010,.add 3501 8027 8010,.add 3502 8005 8010,
  .add 3503 8018 8010,.add 3504 9204 8010,.add 3505 9203 8010,
  .add 3506 9209 8010,.add 3507 9210 8010,.add 3508 8017 8010,
  .add 3509 8016 8010,.add 3510 8002 8010]

/-- ONE fixed code from ordinary low-displacement Y to its ordinary inverse.
It computes the Gram/certificate/inverse, both inverse factors, both padded
adjoint factors and the actual final product. Output reuses the Y words. -/
def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLASourceGramInverseProgram.sources scheme++
  [program NLASourceRecoveryLayout.allocationArguments]++
  NLASourceRecoveryFactorCall.factorSources scheme++
  NLASourceSavedAdjointPaddingProgram.paddingSources++
  [program productArguments,NLAStoredStructuredProductProgram.structuredProductProgram scheme]

def inverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def clock (q R n w y u v anchor : ℕ) : ℕ :=
  NLASourceGramInverseProgram.clock q R n w y u v anchor+20+
  NLASourceRecoveryFactorCall.factorClock q R n w+NLASourceSavedAdjointPaddingProgram.paddingClock n w+
  NLAStoredStructuredProductProgram.productClock q R (productData n w y u v anchor)+13

theorem product_low : LowArguments 8000 productArguments := by
  simp [LowArguments,productArguments,destination]

theorem product_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    NLAStoredStructuredProductProgram.Inputs (productData n w y u v anchor) (run productArguments s) := by
  constructor <;> simp [productData,productArguments,run,applyAssignment,value,destination,
    h.order,h.doubled_width,h.anchor_eq,h.adjoint_y,h.negative_left,h.right_eq,
    h.padded_left,h.padded_right,h.right_nodes,h.left_nodes,h.y_eq,h.zero]

end NLASourceYInverseProgram
