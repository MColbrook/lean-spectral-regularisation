module

/- Attributed higher-client port of ReferenceCauchyPencilTableCallerWork; original guarded
source SHA256 6b84a064a616fed94938e7ae2623406c45021287e5996f36cc294eac310152a9. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableInvariant

def Post (radix n k lambda left right B ticks : ℕ) (initial final : MachineState) : Prop :=
  final.indices 0=samples n ∧ final.indices 1=k ∧ final.indices 15=B ∧
  final.indices 16=evaluationBase n k B ∧
  final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B) ∧
  final.indices 18=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B) ∧
  (∀ row,row<k → ∀ column,column<k → ∀ j,j<samples n →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      value n k lambda left right row column j initial.memory) ∧
  (∀ j,j<samples n → readComplex final.memory (p0Base n k B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (NLAScalarCauchyExternalNodes.point (samples n) j)) ∧
  (∀ x,x<B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x →
    final.memory x=initial.memory x) ∧
  (∀ i,43900 ≤ i → final.indices i=initial.indices i) ∧
  (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧ ticks≤clock radix n k

theorem tableProgram_in_caller (before after : Program) (stop : Instruction)
    (radix n k lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,execute (embedProgram before (tableProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (tableProgram radix) after stop)[final.pc]?=some stop ∧
      Post radix n k lambda left right B ticks initial final := by
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,out,h⟩:=NLAFFTClientReferenceCauchyPencilTableRoot.tableProgram_correct radix n k lambda left right B
    hRadix start rfl hN hK hLambdaArg hLeftArg hRightArg hBArg hLambda hLeft hRight hNorm
  have hStart : relocateState before.length start=initial := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  have hRun:=embedProgram_execute before (tableProgram radix) after stop ticks start out h.execution
  rw [hStart] at hRun
  exact ⟨ticks,relocateState before.length out,hRun,
    embedProgram_halt_target before (tableProgram radix) after stop out h.halted,
    h.count,h.size,h.table,h.valueBase,h.frontier,h.peak,h.values,h.denominators,h.memory,h.indices,h.reals,h.clock⟩

end NLAFFTClientReferenceCauchyPencilTableCaller
