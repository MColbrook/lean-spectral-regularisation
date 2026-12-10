module

public import SpectralRegularisation.Implementation.RootBatchExactHeadSortedSourceWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadDenseTriangleWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadOrientationInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation
def headSourceControl:List ℕ:=[113707,113711,113712,178111,178241,180000,181210,181211,185150,
  187170,187171,187172,187173,187200,187201,187202,187412,187413,187414,187416,186000,186001,186002]
theorem gather_full_keeps_control (left:Bool) {a f:MachineState} {t:ℕ} (go:execute (gatherFullSource left) t a=some f)
    (k:ℕ) (hk:k∈headSourceControl):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ go
  simp only [headSourceControl,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases left <;> unfold programKeepsIndex <;> decide +kernel
theorem head_gather_high (left:Bool) {a f:MachineState} {t:ℕ} (go:execute (gatherFullSource left) t a=some f)
    (k:ℕ) (hk:182000≤k):f.indices k=a.indices k:=by
  have keep:programIndexWritesBelow (gatherFullSource left) 182000:=by cases left <;> unfold programIndexWritesBelow <;> decide +kernel
  exact execute_keeps_large_indices _ _ _ _ _ keep go k hk
theorem conjugate_field_old_targets (matrix:Bool) {a f:MachineState} {t:ℕ} (go:execute (conjugateField matrix) t a=some f)
    (k:ℕ) (hk:k∈[113707,113711,113712,114003,114352,120002,120003,120004]):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ go
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases matrix <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.ExactHead
end
