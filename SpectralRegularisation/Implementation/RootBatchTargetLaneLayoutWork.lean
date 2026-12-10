module

public import SpectralRegularisation.Implementation.RootBatchAllocateIndependentTargetCoefficientsWork
public import SpectralRegularisation.Implementation.RootBatchRoutedTargetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
structure TargetLaneLayout (n m w B:ℕ) (side:Bool) (a:MachineState):Prop where
  guard:B+2*n≤a.indices (sourcePort side 177018)
  afterRows:a.indices (sourcePort side 177018)+2*(m*w)≤a.indices (savedScalePort side)
  afterScales:a.indices (savedScalePort side)+m≤a.indices 125
  live:a.indices 125≤a.indices 31
theorem allocated_target_lane_layout {a f:MachineState} (alloc:CompactTargetAllocation a f) (side:Bool):
    TargetLaneLayout (a.indices 177003) (a.indices 107700) (a.indices (sourcePort side 181210)) (a.indices 31) side f:=by
  cases side
  · change TargetLaneLayout _ _ (a.indices 181210) _ false _
    refine ⟨alloc.right.ge,?_,?_,alloc.frontier.ge⟩
    · change f.indices 177018+2*(a.indices 107700*a.indices 181210)≤f.indices 184209
      rw [alloc.rightScales,←alloc.left];omega
    · change f.indices 184209+a.indices 107700≤f.indices 125
      rw [←alloc.leftScales,alloc.scratch,alloc.node];omega
  · change TargetLaneLayout _ _ (a.indices 181211) _ true _
    refine ⟨?_,?_,?_,alloc.frontier.ge⟩
    · change a.indices 31+2*a.indices 177003≤f.indices 177019
      rw [alloc.left,alloc.right];omega
    · change f.indices 177019+2*(a.indices 107700*a.indices 181211)≤f.indices 184210
      rw [alloc.leftScales,←alloc.rightScales];omega
    · change f.indices 184210+a.indices 107700≤f.indices 125
      rw [alloc.scratch,alloc.node];omega
theorem target_lane_intervals {n m w B:ℕ} {side:Bool} {a:MachineState} (layout:TargetLaneLayout n m w B side a)
    (inside:a.indices 143010<m):
    B≤panelRowAddress a side w ∧ panelRowAddress a side w+2*w≤scaleWordAddress a side ∧
      scaleWordAddress a side<a.indices 125 ∧ a.indices 125≤a.indices 31:=by
  have m':=(Nat.mul_le_mul_right w (Nat.succ_le_of_lt inside))
  rw [Nat.succ_mul] at m'
  unfold panelRowAddress scaleWordAddress
  have g:=layout.guard;have rows:=layout.afterRows;have scales:=layout.afterScales
  exact ⟨by omega,by omega,by omega,layout.live⟩
end NLARootBatch.Packed
end
