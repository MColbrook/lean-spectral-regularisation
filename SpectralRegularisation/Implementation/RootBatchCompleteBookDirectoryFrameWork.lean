module

public import SpectralRegularisation.Implementation.RootBatchPreparedOriginalCofactorBookWork
public import SpectralRegularisation.Implementation.RootBatchSelectedTargetsPreserveGroupDirectoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem marked_book_keeps_source_directories {a f:MachineState} {t:ℕ} (go:execute prepareMarkedCofactorBook t a=some f):
    ∀ k,k∈groupAndCachePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [groupAndCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
