module

public import SpectralRegularisation.Implementation.RootBatchExactHeadSharedPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 210000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation
def auxiliaryHeadPorts:List ℕ:=[140017, 185151, 186203, 186215, 186230, 186231, 187170, 187171, 187172, 187173, 190302, 190379, 130800, 130802, 131141, 131202, 107710, 107700, 177012, 177013, 177014, 177015, 177016, 177017]
theorem auxiliary_head_preparations (left:Bool) (k:ℕ) (mem:k∈auxiliaryHeadPorts):
    programKeepsIndex (sourceTables left) k ∧ programKeepsIndex (queryGenerators left) k:=by
  simp only [auxiliaryHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases left <;> constructor <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.ExactHead
end
