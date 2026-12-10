module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalGainSourcePortsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilDataTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARootBatch.Gather
theorem old_sign_pencil_pointers {a f:MachineState} {t:ℕ} (ex:execute originalTableSigns t a=some f) (k:ℕ) (hk:k∈[91010,130800,130801,130802,131141,131202]): f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
