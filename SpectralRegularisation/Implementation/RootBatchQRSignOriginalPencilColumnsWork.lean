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
theorem old_sign_pencil_columns {a f:MachineState} {t:ℕ} (ex:execute originalTableSigns t a=some f) (k:ℕ) (hk:k∈[131161,131162,131163,131164,131165]): f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
