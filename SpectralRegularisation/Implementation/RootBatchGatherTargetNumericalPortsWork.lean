module

public import SpectralRegularisation.Implementation.RootBatchGatherOriginalTargetAdjugatesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem target_gather_header {a f:MachineState} {u:ℕ} {side:Bool} (go:execute (gatherSelectedCofactor side) u a=some f):
    f.indices 125=a.indices 125 ∧ f.indices 140=a.indices 140 ∧ f.indices 132699=a.indices 132699 ∧ f.indices 31=a.indices 31 ∧
    f.indices 143000=a.indices 143000 ∧ f.indices 143010=a.indices 143010 ∧ f.indices (selectedPanel side)=a.indices (selectedPanel side):=by
  refine ⟨?_,?_,?_,?_,?_,?_,cofactor_gather_panel go⟩ <;>
    apply execute_keeps_index _ _ _ _ _ _ go <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
