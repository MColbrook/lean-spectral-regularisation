module

public import SpectralRegularisation.Implementation.RootBatchCofactorGroupContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

/-- Separate the persistent group directory, active target and destination
from all index scratch instructions of the group contribution. -/
theorem contribution_keeps_directory (left : Bool) {a f : MachineState} {t : ℕ}
    (go : execute (transformedContribution left) t a=some f) :
    (∀ k,133000≤k → f.indices k=a.indices k) ∧ f.indices 132797=a.indices 132797 ∧
      f.indices 132750=a.indices 132750 ∧ ∀ side,f.indices (selectedPanel side)=a.indices (selectedPanel side) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply execute_keeps_large_indices _ _ _ _ _ _ go
    cases left <;> unfold programIndexWritesBelow <;> decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ go;cases left <;> unfold programKeepsIndex <;> decide +kernel
  · apply execute_keeps_index _ _ _ _ _ _ go;cases left <;> unfold programKeepsIndex <;> decide +kernel
  · intro side;apply execute_keeps_index _ _ _ _ _ _ go;cases side <;> cases left <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
