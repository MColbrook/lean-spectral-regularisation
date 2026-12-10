module

public import SpectralRegularisation.Implementation.RootBatchAllocateIndependentTargetCoefficientsWork
public import SpectralRegularisation.Implementation.RootBatchRoutedTargetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
structure SourceTargetBuffers (a f:MachineState) (n m r s:ℕ):Prop where
  dim:f.indices 177003=n
  amount:f.indices 177004=m
  nodes:f.indices 177010=a.indices 130858
  first:a.indices 31≤f.indices 177011
  scratch:f.indices 177011+2≤f.indices 31
  right:f.indices 177018+2*(m*r)≤f.indices 177011
  left:f.indices 177019+2*(m*s)≤f.indices 177011
theorem buffers_from_completed_lanes {a b f:MachineState} {n m r s:ℕ} (sz:b.indices 177003=n)
    (cnt:a.indices 107700=m) (wr:a.indices 181210=r) (wl:a.indices 181211=s) (al:CompactTargetAllocation a b)
    (ix:∀ k,k∈targetProtectedPorts → k≠143010 → k≠184200 → f.indices k=b.indices k):SourceTargetBuffers a f n m r s:=by
  have top:b.indices 177011+2≤b.indices 31:=by rw [al.frontier,al.scratch]
  have r0:=al.right
  have r1:=al.left
  have s0:=al.rightScales
  have s1:=al.leftScales
  have z:=al.node
  rw [cnt,wr] at r1
  rw [cnt,wl] at s0
  rw [cnt] at s1 z
  refine ⟨(ix _ (by decide) (by decide) (by decide)).trans sz,(ix _ (by decide) (by decide) (by decide)).trans (al.count.trans cnt),
    (ix _ (by decide) (by decide) (by decide)).trans al.nodes,?_,?_,?_,?_⟩
  · rw [ix 177011 (by decide) (by decide) (by decide)];omega
  · rw [ix 177011 (by decide) (by decide) (by decide),ix 31 (by decide) (by decide) (by decide)];exact top
  · rw [ix 177018 (by decide) (by decide) (by decide),ix 177011 (by decide) (by decide) (by decide)];omega
  · rw [ix 177019 (by decide) (by decide) (by decide),ix 177011 (by decide) (by decide) (by decide)];omega
end NLARootBatch.Packed
end
