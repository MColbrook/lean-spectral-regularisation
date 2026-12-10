module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstCellRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem first_rank_of_slice {n l u B h:ℕ} (x:Fin n→ℂ) (I:GridKey) (mem:ℕ→ℝ)
    (s:CellSlice x h I l u B mem) (j:Fin n) (hit:sortedRankCell x h j=I):
    FirstCellRank x h j ↔ j.val=l:=by
  have range: l≤j.val ∧ j.val<u:=(s.belongs j).mpr hit
  have old:(l≤(rankEarlier j).val ∧ (rankEarlier j).val<u) ↔ sortedRankCell x h (rankEarlier j)=I:=s.belongs (rankEarlier j)
  change (l≤j.val-1 ∧ j.val-1<u) ↔ _ at old
  unfold FirstCellRank;rw [hit]
  constructor
  · intro first;by_contra ne
    have p:l≤j.val-1 ∧ j.val-1<u:=by omega
    rcases first with zero|other
    · omega
    · exact other (old.mp p)
  · intro first
    by_cases zero:j.val=0
    · exact Or.inl zero
    · apply Or.inr
      intro same;have p:=old.mpr same;omega
end NLARootBatch.MomentGeometry
end
