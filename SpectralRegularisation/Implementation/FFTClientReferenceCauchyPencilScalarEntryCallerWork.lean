module

/- Attributed higher-client port of ReferenceCauchyPencilScalarEntryCallerWork; original
guarded source SHA256 899d7aa6bacbe11df4edf33155857b222a5d7903206f8e01a199f3576caff998.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout

def Post (radix n k row column lambda left right B ticks : ℕ) (initial final : MachineState) : Prop :=
  Geometry n k row column lambda left right B final ∧
  (∀ j,j<n+1 →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (fun i=>readComplex initial.memory left (row*n+i)) (fun i=>readComplex initial.memory right (i*k+column))
        (NLAScalarCauchyExternalNodes.point (n+1) j)) ∧
  (∀ j,j<n+1 →
    readComplex final.memory (NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (n+1) j)) ∧
  final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B) ∧
  final.indices 42319=NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B) ∧
  (∀ x,x<B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x → final.memory x=initial.memory x) ∧
  (∀ x,x<gatherLeft n k B → (∀ j,j<samples n →
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) → final.memory x=initial.memory x) ∧
  (∀ i,43700 ≤ i → final.indices i=initial.indices i) ∧
  (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧ ticks≤clock radix n

theorem scalarEntryProgram_in_caller (before after : Program) (stop : Instruction)
    (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k)
    (hRowArg : initial.indices 43602=row) (hColumnArg : initial.indices 43603=column)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hRow : row<k) (hColumn : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,execute (embedProgram before (scalarEntryProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (scalarEntryProgram radix) after stop)[final.pc]?=some stop ∧
      Post radix n k row column lambda left right B ticks initial final := by
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,out,h⟩:=scalarEntryProgram_correct radix n k row column lambda left right B hRadix start rfl
    hN hK hRowArg hColumnArg hLambdaArg hLeftArg hRightArg hBArg hRow hColumn hLambda hLeft hRight hNorm
  have hStart : relocateState before.length start=initial := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  have hRun:=embedProgram_execute before (scalarEntryProgram radix) after stop ticks start out h.execution
  rw [hStart] at hRun
  have hGeometry : Geometry n k row column lambda left right B (relocateState before.length out) :=
    geometry_transfer n k row column lambda left right B out _ h.geometry (fun _ _=>rfl)
  exact ⟨ticks,relocateState before.length out,hRun,
    embedProgram_halt_target before (scalarEntryProgram radix) after stop out h.halted,
    hGeometry,h.values,h.denominators,h.frontier,h.denominatorPointer,h.memory,h.stableFrame,h.indices,h.reals,h.clock⟩

end NLAFFTClientReferenceCauchyPencilScalarEntry
