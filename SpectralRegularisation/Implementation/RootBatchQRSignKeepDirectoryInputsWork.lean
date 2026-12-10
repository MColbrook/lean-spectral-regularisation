module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrepareRecordedGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def signPersistentPorts : List ℕ:=[114003,114352,120002,120003,120004,179050,180000,180012,180013,181220,181239]
theorem prepare_group_persistent_ports (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signPrepareDirectoryGroup side) t a=some f)
    (k : ℕ) (hk : k∈signPersistentPorts):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [signPersistentPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
