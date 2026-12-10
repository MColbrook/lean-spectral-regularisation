module

public import SpectralRegularisation.Implementation.RootBatchOriginalTablesToGainWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAddressesToInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option maxRecDepth 26000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames NLARootBatch.Gather
def originalSignsPorts : List ℕ:=[114003,114352,120002,120003,120004,177002,177003,177004,178110,178111,178240,178241,179060,179061,180000,180012,180013,183040,183041]
theorem stored_signs_keep_source_ports {a f : MachineState} {t : ℕ} (ex : execute originalTableSigns t a=some f):
    ∀ k,k∈originalSignsPorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [originalSignsPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
