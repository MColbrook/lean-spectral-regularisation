module

public import SpectralRegularisation.Implementation.RootBatchQRSignQueryRecordedGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames
def signQueryPorts : List ℕ := [114003,114352,120002,120003,120004,179007,179008,179013,179050,180000,180012,180013,181220,181239]
theorem query_group_stable_ports (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signQueryDirectoryGroup side) t a=some f)
    (k : ℕ) (hk : k∈signQueryPorts):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [signQueryPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
