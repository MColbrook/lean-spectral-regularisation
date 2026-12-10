module

public import SpectralRegularisation.Implementation.RootBatchActualMomentCountToMarkedTargetsWork
public import SpectralRegularisation.Implementation.RootBatchCompleteBothMarkedCofactorsWork
public import SpectralRegularisation.Implementation.RootBatchAllocateAndBoundCofactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.Gather
def groupAndCachePorts:List ℕ:=[180012,183040,183041,179060,179061]
theorem count_and_label_static_directories {a f:MachineState} {t:ℕ} (go:execute momentCountAndLabels t a=some f):
    ∀ k,k∈groupAndCachePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [groupAndCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem cofactor_setup_static_directories {a f:MachineState} {t:ℕ} (go:execute allocateAndBoundTargets t a=some f):
    ∀ k,k∈groupAndCachePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [groupAndCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem cofactor_lanes_static_directories {a f:MachineState} {t:ℕ} (go:execute bothOriginalCofactorLanes t a=some f):
    ∀ k,k∈groupAndCachePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [groupAndCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
