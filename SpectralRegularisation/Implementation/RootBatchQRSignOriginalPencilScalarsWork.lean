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
theorem old_sign_pencil_scalars {a f:MachineState} {t:ℕ} (ex:execute originalTableSigns t a=some f) (k:ℕ) (hk:k∈[90000,106180,131160,131161,131162,131163]): f.registers k=a.registers k:=by
  apply execute_keeps_real _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> unfold programKeepsReal <;> decide +kernel
end NLARootBatch.Packed
end
