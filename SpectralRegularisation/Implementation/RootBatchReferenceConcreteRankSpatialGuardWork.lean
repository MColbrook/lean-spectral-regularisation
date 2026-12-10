module

public import SpectralRegularisation.Implementation.RootBatchReferenceProtectedPairFromCheckpointWork
public import SpectralRegularisation.Implementation.RootBatchRankSourceAndDirectoryGuardWork
public import SpectralRegularisation.Implementation.RootBatchStaticRankHeadersAndAnchorWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentGeometry
open NLARootBatch.ReferenceStarter NLARootBatch.Log.Pack
def originalRankSpatialPorts : List ℕ :=
  (sourceAndDirectoryPorts ++ persistentHeadPorts ++ factorCachePorts ++ growingReferencePorts ++
    [107700,107710,130801,183049,187460,187461,187462,187463,187464,187465,187466,190302,190379]).eraseDups
theorem concrete_guard_covers_heads : ∀ i∈persistentHeadPorts, i∈safeSpatialGuards (183049::originalRankSpatialPorts) := by
  intro i hi
  simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end NLARootBatch.MomentGeometry
end
