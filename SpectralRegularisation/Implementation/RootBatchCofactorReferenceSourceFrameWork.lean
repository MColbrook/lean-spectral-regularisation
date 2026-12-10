module

public import SpectralRegularisation.Implementation.RootBatchActualFastCofactorProducerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 150000
set_option maxHeartbeats 1750000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def heldReferencePorts : List ℕ := [113707, 114003, 114352, 118000, 120001, 120002, 120003, 120004, 178111, 178241, 180000, 180012, 180013, 181210, 181211, 181212, 181213, 183040, 183041, 185150, 186000, 186001, 186002, 186215, 186230, 186231]
theorem initial_adjoint_preserves_sources {a b:MachineState} {t:ℕ} (go:execute fastInitialAdjoint t a=some b) (k:ℕ) (hk:k∈heldReferencePorts):
    b.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ go
  simp only [heldReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Pairing
end
