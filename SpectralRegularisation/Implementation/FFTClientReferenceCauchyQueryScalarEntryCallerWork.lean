module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryCallerWork; original source SHA256
7e888d3d7792dbf27f7492e35e0fd75d87d00af13e07a9b2f395cf6c679a90fe. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

def Post (radix n k r row column lambda left right B ticks : ℕ) (initial final : MachineState) : Prop :=
  Geometry n k r row column lambda left right B final ∧
  (∀ j,j<r →
    readComplex final.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (fun i=>readComplex initial.memory left (row*n+i)) (fun i=>readComplex initial.memory right (i*k+column))
        (readComplex initial.memory (initial.indices 44001) j)) ∧
  (∀ j,j<r →
    readComplex final.memory (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory (initial.indices 44001) j)) ∧
  final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B) ∧
  final.indices 42319=NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B) ∧
  (∀ x,x<B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x → final.memory x=initial.memory x) ∧
  (∀ x,x<gatherLeft n k r B → (∀ j,j<samples r →
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j ∧
    x≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j+1) → final.memory x=initial.memory x) ∧
  (∀ i,43700 ≤ i → final.indices i=initial.indices i) ∧
  (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧ ticks≤clock radix n r

theorem scalarEntryProgram_in_caller (before after : Program) (stop : Instruction)
    (radix n k r row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hN : initial.indices 43600=n) (hK : initial.indices 43601=k) (hR : initial.indices 44000=r)
    (hRowArg : initial.indices 43602=row) (hColumnArg : initial.indices 43603=column)
    (hLambdaArg : initial.indices 43604=lambda) (hLeftArg : initial.indices 43605=left)
    (hRightArg : initial.indices 43606=right) (hBArg : initial.indices 43607=B)
    (hRow : row<k) (hColumn : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueryBefore : initial.indices 44001+2*r≤B)
    (hAway : ∀ j<r,∀ i<n,readComplex initial.memory (initial.indices 44001) j≠readComplex initial.memory lambda i) :
    ∃ ticks final,execute (embedProgram before (scalarEntryProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (scalarEntryProgram radix) after stop)[final.pc]?=some stop ∧
      Post radix n k r row column lambda left right B ticks initial final := by
  let start : MachineState:={initial with pc:=0}
  obtain ⟨ticks,out,h⟩:=scalarEntryProgram_correct radix n k r row column lambda left right B hRadix start rfl
    hN hK hR hRowArg hColumnArg hLambdaArg hLeftArg hRightArg hBArg hRow hColumn hLambda hLeft hRight hQueryBefore hAway
  have hStart : relocateState before.length start=initial := by
    simp only [relocateState,start,Nat.add_zero,Nat.zero_add]
    rw [←hp]
  have hRun:=embedProgram_execute before (scalarEntryProgram radix) after stop ticks start out h.execution
  rw [hStart] at hRun
  have hGeometry : Geometry n k r row column lambda left right B (relocateState before.length out) :=
    geometry_transfer n k r row column lambda left right B out _ h.geometry (fun _ _=>rfl)
  exact ⟨ticks,relocateState before.length out,hRun,
    embedProgram_halt_target before (scalarEntryProgram radix) after stop out h.halted,
    hGeometry,h.values,h.denominators,h.frontier,h.denominatorPointer,h.memory,h.stableFrame,h.indices,h.reals,h.clock⟩

end NLAFFTClientReferenceCauchyQueryScalarEntry
