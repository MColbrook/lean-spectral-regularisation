module

public import SpectralRegularisation.Implementation.RootBatchInitializedQRPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem initialized_qr_indices (left : Bool) {a f : MachineState} {t : ℕ}
    (ex : execute (initializedQRRow left) t a=some f) :
    ∀ k,133017≤k → f.indices k=a.indices k :=by
  apply execute_keeps_large_indices _ _ _ _ _ _ ex
  cases left <;> unfold programIndexWritesBelow <;> decide +kernel
end NLARootBatch.Packed
end
