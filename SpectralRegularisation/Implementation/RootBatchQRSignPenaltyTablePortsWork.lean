module

public import SpectralRegularisation.Implementation.RootBatchPenaltyInstallPartWork
public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARootBatch.Packed
def partControlIndices:List ℕ:=[118000,130800,131161,131162,131163,131164,131165,91010,180000,184001]
def partControlReals:List ℕ:=[131160,131161,131162,131163,90000]
theorem proxy_table_control_indices {a f:MachineState} {t:ℕ} (ex:execute realTable t a=some f) (k:ℕ) (hk:k∈partControlIndices):
    f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [partControlIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem proxy_table_control_reals {a f:MachineState} {t:ℕ} (ex:execute realTable t a=some f) (k:ℕ) (hk:k∈partControlReals):
    f.registers k=a.registers k:=by
  apply execute_keeps_real _ _ _ _ _ _ ex
  simp only [partControlReals,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsReal <;> decide +kernel
end NLARootBatch.Proxy
end
