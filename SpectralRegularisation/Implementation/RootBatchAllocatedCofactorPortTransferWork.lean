module

public import SpectralRegularisation.Implementation.RootBatchAllocateIndependentTargetCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def allocatedHeaderPorts:List ℕ:=[184205,177010,177004,177016,177017,177018,177019,184209,184210,177011,125,31,130857,130858,143010,184211]
theorem CompactTargetAllocation.transport {a b f:MachineState} (data:CompactTargetAllocation a b)
    (ix:∀ k,k∈allocatedHeaderPorts → f.indices k=b.indices k):CompactTargetAllocation a f:=by
  refine ⟨(ix _ (by decide)).trans data.labels,(ix _ (by decide)).trans data.nodes,(ix _ (by decide)).trans data.count,
    (ix _ (by decide)).trans data.rightWidth,(ix _ (by decide)).trans data.leftWidth,(ix _ (by decide)).trans data.right,?_,?_,?_,?_,?_,?_,?_,?_,
    (ix _ (by decide)).trans data.ordinal,(ix _ (by decide)).trans data.one⟩
  · rw [ix 177019 (by decide),ix 177018 (by decide)];exact data.left
  · rw [ix 184209 (by decide),ix 177019 (by decide)];exact data.rightScales
  · rw [ix 184210 (by decide),ix 184209 (by decide)];exact data.leftScales
  · rw [ix 177011 (by decide),ix 184210 (by decide)];exact data.node
  · rw [ix 125 (by decide),ix 177011 (by decide)];exact data.scratch
  · rw [ix 31 (by decide),ix 125 (by decide)];exact data.frontier
  · rw [ix 130857 (by decide),ix 177018 (by decide)];exact data.rightPanel
  · rw [ix 130858 (by decide),ix 177019 (by decide)];exact data.leftPanel
end NLARootBatch.Packed
end
