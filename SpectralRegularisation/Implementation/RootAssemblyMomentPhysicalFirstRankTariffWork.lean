module

public import SpectralRegularisation.Implementation.RootAssemblyMomentDistinctCellTariffWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFirstRankMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

theorem first_rank_unique {k h:ℕ}(x:Fin k→ℂ)(i j:Fin k)
    (si:FirstCellRank x h i)(sj:FirstCellRank x h j)(eq:sortedRankCell x h i=sortedRankCell x h j)
    {l u B:ℕ}{mem:ℕ→ℝ}(s:CellSlice x h (sortedRankCell x h i) l u B mem):i=j:=by
  apply Fin.ext
  exact ((first_rank_of_slice x _ _ s i rfl).mp si).trans (((first_rank_of_slice x _ _ s j eq.symm).mp sj).symm)

theorem sum_first_rows {k h:ℕ}(x:Fin k→ℂ)(owners:Finset (Fin k))(fee:GridKey→ℕ)
    (first:∀j∈owners,FirstCellRank x h j)
    (block:∀j∈owners,∃ l u B mem,CellSlice x h (sortedRankCell x h j) l u B mem):
    (∑ j∈owners,fee (sortedRankCell x h j))≤∑ I∈occupied (fun i=>sourceKey (cellWidth h) (x i)),fee I:=by
  classical
  have inj:Set.InjOn (sortedRankCell x h) (owners:Set (Fin k)):=by
    intro i hi j hj eq;obtain ⟨l,u,B,mem,ps⟩:=block i hi
    exact first_rank_unique x i j (first _ hi) (first _ hj) eq ps
  have sub:owners.image (sortedRankCell x h)⊆occupied (fun i=>sourceKey (cellWidth h) (x i)):=by
    intro I e;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp e
    exact Finset.mem_image.mpr ⟨spatialPermutation x h j,Finset.mem_univ _,rfl⟩
  calc
    _=∑I∈owners.image (sortedRankCell x h),fee I:=(Finset.sum_image inj).symm
    _≤_:=Finset.sum_le_sum_of_subset sub
end NLARootBatch.MomentConstruction
end
