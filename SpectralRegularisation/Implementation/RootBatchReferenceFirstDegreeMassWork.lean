module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureRankPriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLocateTargetCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

theorem first_rank_at_lower {k h l u:ℕ} {x:Fin k→ℂ} {I:GridKey} (b:LocatedRange x h I l u) (j:Fin k)
    (key:sortedRankCell x h j=I) (first:FirstCellRank x h j):j.val=l:=by
  have atj:= (b.exactly j).mpr key
  by_contra bad
  have old:l≤(rankEarlier j).val ∧ (rankEarlier j).val<u:=by change l≤j.val-1 ∧ j.val-1<u;omega
  have same:sortedRankCell x h (rankEarlier j)=I:=(b.exactly _).mp old
  rcases first with zero|no
  · omega
  · exact no (same.trans key.symm)

/-- Occupied cells have one charged row group per level; each low label is counted at most once. -/
theorem first_degree_mass {k h:ℕ} (x:Fin k→ℂ)
    (ranges:∀ j:Fin k,FirstCellRank x h j → ∃ l u,LocatedRange x h (sortedRankCell x h j) l u):
    (∑ j:Fin k,occupiedDegree x h j)≤k:=by
  classical
  let active:=Finset.univ.filter (FirstCellRank x h)
  let key:=fun i:Fin k=>sourceKey (cellWidth h) (x i)
  let cells:=Finset.univ.image key
  have atFirst(j:Fin k)(inside:j∈active):FirstCellRank x h j:=(Finset.mem_filter.mp inside).2
  have unique:Set.InjOn (sortedRankCell x h) (active:Set (Fin k)):=by
    intro i hi j hj eq
    obtain ⟨l,u,ran⟩:=ranges i (atFirst _ hi)
    apply Fin.ext
    exact (first_rank_at_lower ran i rfl (atFirst _ hi)).trans (first_rank_at_lower ran j eq.symm (atFirst _ hj)).symm
  have subset:active.image (sortedRankCell x h)⊆cells:=by
    intro J mem
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨spatialPermutation x h j,Finset.mem_univ _,rfl⟩
  calc
    _ = ∑ j∈active,sourceCellDegree x h (sortedRankCell x h j) := by simp [occupiedDegree,active,Finset.sum_filter]
    _ = ∑ I∈active.image (sortedRankCell x h),sourceCellDegree x h I := (Finset.sum_image unique).symm
    _ ≤ ∑ I∈cells,sourceCellDegree x h I := Finset.sum_le_sum_of_subset subset
    _ = (Finset.univ:Finset (Fin k)).card :=by
      unfold sourceCellDegree
      exact (Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩)).symm
    _ = k :=by simp
end NLARootBatch.MomentGeometry
end
