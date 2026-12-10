module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsFromGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARealRegisterFrames
def heldPencilIndices : List ℕ:=[91010,130800,130801,130802,131141,131161,131162,131163,131164,131165,131202]
theorem coordinate_phase_indices {a f : MachineState} {t : ℕ} (ex : execute phaseSignCoordinates t a=some f)
    (k : ℕ) (hk : k∈heldPencilIndices):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [heldPencilIndices,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
