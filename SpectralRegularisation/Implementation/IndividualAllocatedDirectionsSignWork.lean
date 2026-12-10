module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsSignFramesWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsConventionalWork

@[expose] public section

/-! The actual translated marshaller and true-mode dyadic selector run from
the internally materialized ordinary arrays. No physical trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMemoryBaseCompiler
  NLAIndividualPhysicalSigns NLAIndividualAllocatedDirectionsState
open scoped BigOperators Matrix.Norms.L2Operator

theorem sign_stage {initial current : MachineState} (h : Persistent initial current)
    (hn : 1 ≤ initial.indices 0) (X Y : CMatrix (initial.indices 0)) (hYX : Y*X=1)
    (weights : Fin (initial.indices 0) → ℝ) (hWeights : ∀ i,0 ≤ weights i)
    (hInput : ConventionalSignInputs false weights (fun i j=>Y i j) (fun i j=>X j i)
      (virtualLeft (initial.indices 0)) (virtualRight (initial.indices 0)) (virtualWeights (initial.indices 0))
      (logicalView (initial.indices 31) current)) :
    ∃ (k sourceTicks : ℕ) (logicalFinal final : MachineState),
      ChainExecution [translatedProgram] current (2*sourceTicks+1) final ∧
      sourceTicks ≤ 1700*(initial.indices 0)^2 ∧ Persistent initial final ∧
      StateRel 110900 110901 (initial.indices 31) logicalFinal final ∧
      ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) logicalFinal.memory k ∧
      (2^k)^2 < 4*initial.indices 0 ∧
      ‖storedOutputDirection (initial.indices 0) logicalFinal.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0))‖ ≤ 1/2 ∧
      ‖storedOutputDirection (initial.indices 0) logicalFinal.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0)‖ ≤ 1/2 ∧
      (∀ a,initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ a →
        final.memory a=current.memory a) := by
  have hInput0 : ConventionalSignInputs false weights (fun i j=>Y i j) (fun i j=>X j i)
      (virtualLeft (initial.indices 0)) (virtualRight (initial.indices 0)) (virtualWeights (initial.indices 0))
      (logicalView (initial.indices 31) {current with pc:=0}) :=
    ⟨hInput.dimension,hInput.coordinates,hInput.leftBase,hInput.rightBase,hInput.weightBase,
      hInput.clearLeft,hInput.clearRight,hInput.clearWeights,hInput.weights,hInput.leftWords,hInput.rightWords⟩
  obtain ⟨k,sourceTicks,logicalFinal,final,he,hh,hRel,hLow,hHigh,hIndices,hComputed,hScale,hLeft,hRight,hMass,hTicks⟩:=
    translated_signs hn X Y hYX weights hWeights {current with pc:=0} rfl
      h.parameters.dimensions.2.1 hInput0
  have hRay : ∀ a,initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ a →
      final.memory a=current.memory a := by
    simpa only [Nat.add_assoc] using translated_ray (initial.indices 31)
      (scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0) current.memory final.memory hHigh
  have hFinal : Persistent initial final :=
    (h.pc_transfer 0).sign_run (2*sourceTicks) he hRel.base_value hIndices hLow hRay
  refine ⟨k,sourceTicks,logicalFinal,final,?_,hTicks,hFinal,hRel,hComputed,hScale,hLeft,hRight,hRay⟩
  have hTrace : ChainExecution [translatedProgram] current (2*sourceTicks+1+0) final :=
    .cons _ [] current final final (2*sourceTicks) 0 he hh (.nil final)
  simpa only [Nat.add_zero] using hTrace

end NLAIndividualAllocatedDirectionsExecution
end
