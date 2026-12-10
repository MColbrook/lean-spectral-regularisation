module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstDegreeMassWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellOverlapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
open NLARootBatch.MomentConstruction
def neighborhoodDegree {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(i:Fin k):ℕ:=by
  classical
  exact if FirstCellRank x h i then (neighborhoodSources 40 (fun v=>sourceKey (cellWidth h) (x v)) (sortedRankCell x h i)).card else 0
theorem cached_neighborhood_count {n d p floor record top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ}
    (w:PublishedWindow p floor record top x h j R mem)(first:FirstCellRank x h j):
    w.rows.length=neighborhoodDegree x h j:=by
  classical
  have eq:w.rows.toFinset=neighborhoodSources 40 (fun v=>sourceKey (cellWidth h) (x v)) (sortedRankCell x h j):=by
    ext v;simpa [neighborhoodSources] using w.rowKeys v
  rw [neighborhoodDegree,if_pos first,←eq,List.toFinset_card_of_nodup w.uniqueR]
theorem occupied_neighborhood_mass {k h:ℕ} (x:Fin k→ℂ)
    (ranges:∀ j:Fin k,FirstCellRank x h j → ∃ l u,LocatedRange x h (sortedRankCell x h j) l u):
    (∑ j:Fin k,neighborhoodDegree x h j)≤6561*k:=by
  classical
  let active:=Finset.univ.filter (FirstCellRank x h)
  let key:=fun i:Fin k=>sourceKey (cellWidth h) (x i)
  have atFirst(i:Fin k)(hi:i∈active):FirstCellRank x h i:=(Finset.mem_filter.mp hi).2
  have only:Set.InjOn (sortedRankCell x h) (active:Set (Fin k)):=by
    intro i hi j hj same
    obtain ⟨l,u,ran⟩:=ranges i (atFirst i hi)
    exact Fin.ext ((first_rank_at_lower ran i rfl (atFirst i hi)).trans (first_rank_at_lower ran j same.symm (atFirst j hj)).symm)
  have subset:active.image (sortedRankCell x h)⊆occupied key:=by
    intro I mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨spatialPermutation x h j,Finset.mem_univ _,rfl⟩
  calc
    _=∑ j∈active,(neighborhoodSources 40 key (sortedRankCell x h j)).card:=by simp [neighborhoodDegree,Finset.sum_filter,active,key]
    _=∑ I∈active.image (sortedRankCell x h),(neighborhoodSources 40 key I).card:=by rw [Finset.sum_image only]
    _≤∑ I∈occupied key,(neighborhoodSources 40 key I).card:=Finset.sum_le_sum_of_subset subset
    _≤k*(2*40+1)^2:=total_neighborhood_lengths 40 key
    _=6561*k:=by ring
end NLARootBatch.MomentGeometry
end
