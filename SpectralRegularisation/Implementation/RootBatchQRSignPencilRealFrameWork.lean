module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsFromGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARealRegisterFrames
def heldPencilReals : List ℕ:=[90000,106180,131160,131161,131162,131163]
theorem coordinate_phase_reals {a f : MachineState} {t : ℕ} (ex : execute phaseSignCoordinates t a=some f)
    (k : ℕ) (hk : k∈heldPencilReals):f.registers k=a.registers k:=by
  apply execute_keeps_real _ _ _ _ _ _ ex
  simp only [heldPencilReals,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> unfold programKeepsReal <;> decide +kernel
end NLARootBatch.Packed
end
