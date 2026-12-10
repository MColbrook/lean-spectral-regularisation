module

public import SpectralRegularisation.Implementation.RootBatchPairFromGenuineSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 180000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def heldRawPairPorts:List ℕ:=[113707,113711,113712,114003,114352,118000,120001,120002,120003,120004,178111,178241,
  180000,180012,180013,181210,181211,181212,181213,183040,183041,185150,186000,186001,186002,187170,187171,187172,187173,187200,187201,187202]
theorem pair_tail_source_pointers {a f:MachineState} {t:ℕ} (go:execute (sequenceProgram transposeRightRows publishedPairSum) t a=some f) (k:ℕ) (member:k∈heldRawPairPorts):
    f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ go
  simp only [heldRawPairPorts,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Pairing
end
