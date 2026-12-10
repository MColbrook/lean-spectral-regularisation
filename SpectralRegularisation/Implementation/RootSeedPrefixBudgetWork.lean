module

public import SpectralRegularisation.Implementation.RootSeedPrefixProgramWork

@[expose] public section

/-! The root budget depends only on the actual dimension, original real
tolerance and coefficient frontier. Its state is fixed before execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixBudget
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPrefixProgram NLARootSeedCoefficientMatrixMachine

theorem target_budget_congr (a b : MachineState) (h0 : a.indices 0=b.indices 0)
    (h31 : a.indices 31=b.indices 31) (hd : a.registers 89=b.registers 89) :
    NLARootSeedTargetRowProgram.timeBudget a=NLARootSeedTargetRowProgram.timeBudget b := by
  unfold NLARootSeedTargetRowProgram.timeBudget NLARootSeedTargetPoleProgram.timeBudget
    NLARootSeedRootJitterProgram.timeBudget NLARootSeedRootJitterProgram.rootBudget
    NLARootSeedRootJitterProgram.jitterExponent NLARootSeedRootJitterProgram.precisionBits
    NLARootSeedRealPrecisionExecution.countLevel NLARootSeedRealPrecisionExecution.countInput
  rw [h0,h31,hd]

theorem coefficient_frontier {q R : ℕ} {initial final : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R initial final) :
    final.indices 31=coefficientFrontier q R initial := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  have hp := characteristic_pointer_values hMid.characteristic
  rw [hC.frontier]
  unfold coefficientFrontier workspaceEnd inverseBase productBase upperBase reverseBase polynomialFrontier
  simpa only [hp.1,hp.2.2.1,hp.2.2.2]

theorem coefficient_target_budget {q R : ℕ} {initial final : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R initial final) :
    NLARootSeedTargetRowProgram.timeBudget final=
      NLARootSeedTargetRowProgram.timeBudget (budgetInput q R initial) := by
  apply target_budget_congr
  · exact h.count
  · simpa only [budgetInput,Function.update_self] using coefficient_frontier h
  · exact h.reals 89 (by decide)

end NLARootSeedPrefixBudget
end
