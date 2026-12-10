module

public import SpectralRegularisation.Implementation.FastL1TreeInsertMetadataWork

@[expose] public section

/-! Original-label scene derived from the actual record-sort conclusions.
Std's Perm.mem_iff, Perm.map/nodup_iff, Pairwise.map/of_map and indexed
membership/order facts are reused directly with attribution. The source
statement was independently reviewed by AI Root before these bodies. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SortedScene
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1TreeInsertMetadata NLAFastL1KeyLabelOrder

theorem exists_original_label_scene (n : ℕ) (make : ℕ → Record) (xs : List Record)
    (hLabel : ∀ i,i<n → label (make i)=(i:ℝ))
    (hPerm : xs.Perm ((List.range n).map make)) (hSorted : xs.Pairwise (· ≤ ·)) :
    ∃ labels : ℕ → ℕ,Scene xs labels ∧ xs.length=n ∧
      (∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=make (labels g)) ∧
      (∀ j,j<n → ∃ g,g<xs.length ∧ labels g=j ∧ xs.getD g defaultRecord=make j) := by
  classical
  have hLength : xs.length=n:=by simpa using hPerm.length_eq
  have hWitness : ∀ g,g<xs.length → ∃ j,j<n ∧ xs.getD g defaultRecord=make j:=by
    intro g hg
    have hMem : xs.getD g defaultRecord∈xs:=by
      rw [getD_eq_getElem xs g defaultRecord hg]
      exact List.getElem_mem hg
    obtain ⟨j,hj,hEq⟩:=List.mem_map.mp (hPerm.mem_iff.mp hMem)
    exact ⟨j,List.mem_range.mp hj,hEq.symm⟩
  let labels : ℕ → ℕ:=fun g=>if hg:g<xs.length then Classical.choose (hWitness g hg) else 0
  have hSpec : ∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=make (labels g):=by
    intro g hg
    dsimp only [labels]
    rw [dif_pos hg]
    exact Classical.choose_spec (hWitness g hg)
  have hWord : ∀ g,g<xs.length → label (xs.getD g defaultRecord)=(labels g:ℝ):=by
    intro g hg
    rw [(hSpec g hg).2]
    exact hLabel (labels g) (hSpec g hg).1
  have hInputLabels : (((List.range n).map make).map label)=(List.range n).map (fun i : ℕ=>(i:ℝ)):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact hLabel i (List.mem_range.mp hi)
  have hMapPerm : (xs.map label).Perm ((List.range n).map (fun i : ℕ=>(i:ℝ))):=by
    rw [←hInputLabels]
    exact hPerm.map label
  have hCastInj : Function.Injective (fun i : ℕ=>(i:ℝ)):=by
    intro i j hEq
    change (i:ℝ)=(j:ℝ) at hEq
    exact_mod_cast hEq
  have hCastNodup : ((List.range n).map (fun i : ℕ=>(i:ℝ))).Nodup:=
    List.Pairwise.map (fun i : ℕ=>(i:ℝ)) (fun _ _ hNe hEq=>hNe (hCastInj hEq)) List.nodup_range
  have hLabels : (xs.map label).Nodup:=hMapPerm.nodup_iff.mpr hCastNodup
  have hPairs : xs.Pairwise (fun a b=>label a≠label b):=
    List.Pairwise.of_map label (fun _ _ h=>h) hLabels
  have hInj : ∀ i,i<xs.length → ∀ j,j<xs.length → labels i=labels j → i=j:=by
    intro i hi j hj hEq
    have hReal : label (xs.getD i defaultRecord)=label (xs.getD j defaultRecord):=by
      rw [hWord i hi,hWord j hj,hEq]
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hLt|hGt
    · have hDistinct : label (xs.getD i defaultRecord)≠label (xs.getD j defaultRecord):=by
        rw [getD_eq_getElem xs i defaultRecord hi,getD_eq_getElem xs j defaultRecord hj]
        exact List.Pairwise.rel_getElem_of_lt hi hj hPairs hLt
      exact hDistinct hReal
    · have hDistinct : label (xs.getD j defaultRecord)≠label (xs.getD i defaultRecord):=by
        rw [getD_eq_getElem xs j defaultRecord hj,getD_eq_getElem xs i defaultRecord hi]
        exact List.Pairwise.rel_getElem_of_lt hj hi hPairs hGt
      exact hDistinct hReal.symm
  refine ⟨labels,⟨pairwise_earlier xs hSorted hLabels,hWord,hInj⟩,hLength,hSpec,?_⟩
  intro j hj
  have hMemInput : make j∈(List.range n).map make:=List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  obtain ⟨g,hg,hGet⟩:=List.mem_iff_getElem.mp (hPerm.mem_iff.mpr hMemInput)
  have hGetD : xs.getD g defaultRecord=make j:=by
    rw [getD_eq_getElem xs g defaultRecord hg]
    exact hGet
  have hCastEq : (labels g:ℝ)=(j:ℝ):=by rw [←hWord g hg,hGetD,hLabel j hj]
  have hLabelEq : labels g=j:=by exact_mod_cast hCastEq
  exact ⟨g,hg,hLabelEq,hGetD⟩

end NLAFastL1SortedScene
end
