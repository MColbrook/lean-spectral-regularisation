module

public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARealRegisterFrames
def cofactorTargetPorts:List ℕ:=[31,125,140,113711,113712,132699,143000,143010,177003,177010,177016,177017,177018,177019,184200,184205,184206,184207,184208,184209,184210,184211]
theorem normalized_target_ports {a f:MachineState} {t:ℕ} {side:Bool} (go:execute (gatherNormalizedTarget side) t a=some f):
    ∀ k,k∈cofactorTargetPorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [cofactorTargetPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
