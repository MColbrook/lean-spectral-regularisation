module

public import SpectralRegularisation.Implementation.RootBatchWholeSelectedTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem evaluate_target_persistent_indices (left : Bool) {a f : MachineState} {t : ℕ}
    (ex : execute (evaluateTarget left) t a=some f) :
    (∀ k,133017≤k → f.indices k=a.indices k) ∧ f.indices 133012=a.indices 133012 :=by
  constructor
  · apply execute_keeps_large_indices _ _ _ _ _ _ ex
    cases left <;> unfold programIndexWritesBelow <;> decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ ex
    cases left <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
