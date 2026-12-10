module

public import SpectralRegularisation.Implementation.RootBatchOrdinalTargetProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
structure IndependentTargetRanges (a:MachineState) (m r s:ℕ):Prop where
  rightToLeft:ordinalRow (a.indices 177018) r m≤a.indices 177019
  leftToScale:ordinalRow (a.indices 177019) s m≤a.indices 184209
  splitScale:a.indices 184209+m≤a.indices 184210
  room:a.indices 184210+m≤a.indices 125
theorem independent_ranges_of_allocation {a f:MachineState} (h:CompactTargetAllocation a f):
    IndependentTargetRanges f (a.indices 107700) (a.indices 181210) (a.indices 181211):=by
  refine ⟨h.left.ge,h.rightScales.ge,h.leftScales.ge,?_⟩
  rw [←h.node,h.scratch];omega
theorem right_rows_survive_left {a:MachineState} {old new:ℕ→ℝ} {m r s:ℕ} {test:ℕ→ℝ→Prop} {word:ℕ→ℝ→ℕ→ℂ}
    (ranges:IndependentTargetRanges a m r s) (data:TargetRowsDone old (a.indices 177018) (a.indices 184209) r m test word)
    (frame:∀ x,x<a.indices 125 → OutsideTargetRows (a.indices 177019) (a.indices 184210) s m x → new x=old x):
    TargetRowsDone new (a.indices 177018) (a.indices 184209) r m test word:=by
  have lr:=ranges.rightToLeft
  have le:=ranges.leftToScale
  have ss:=ranges.splitScale
  have top:=ranges.room
  have base:a.indices 177019≤ordinalRow (a.indices 177019) s m:=by unfold ordinalRow;omega
  intro j hj
  obtain ⟨P,sc,ok,words⟩:=data j hj
  have endR:=ordinal_row_mono (base:=a.indices 177018) (w:=r) (Nat.succ_le_of_lt hj)
  rw [ordinal_row_succ] at endR
  have scale:new (a.indices 184209+j)=old (a.indices 184209+j):=frame _ (by omega) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  refine ⟨P,scale.trans sc,ok,?_⟩
  intro k hk;apply Eq.trans _ (words k hk)
  apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ (a.indices 177019) _ _ (fun x hx=>frame x (by omega) ⟨Or.inl hx,Or.inl (by omega)⟩)
  omega
end NLARootBatch.Packed
end
