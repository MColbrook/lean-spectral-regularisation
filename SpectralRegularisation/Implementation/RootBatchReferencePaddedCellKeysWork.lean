module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCellKeysWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLeafWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellIntervalWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLAFastL1Record NLAFastL1RecordMemory

def paddedCellKeys {n:ℕ} (x:Fin n→ℂ) (h j:ℕ):ℝ:=
  if lt:j<(sortedCells x h).length then scalarCellKey h (sortedCells x h)[j] else (2:ℝ)^h*(2:ℝ)^h

theorem cell_key_under_sentinel {h:ℕ} {I:GridKey} (inside:inGrid h I):
    (cellCode h I:ℝ)+1 ≤ (2:ℝ)^h*(2:ℝ)^h:=by
  have hi:cellCode h I<(4:ℤ)^h:=by
    have v:=(spatial_code_bounds inside).2;unfold spatialCode at v;omega
  have hn:cellCode h I+1≤(4:ℤ)^h:=by omega
  have num:(cellCode h I:ℝ)+1≤(4:ℝ)^h:=by exact_mod_cast hn
  rw [←mul_pow];norm_num;exact num

theorem padded_keys_sorted {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (rad:∀ i,‖x i‖≤2):Monotone (paddedCellKeys x h):=by
  intro i j ij
  have ord:=sorted_cell_code_order x h rad
  unfold paddedCellKeys
  split_ifs with hi hj hj
  · rcases Nat.eq_or_lt_of_le ij with eq|lt
    · subst j;rfl
    · exact List.pairwise_iff_getElem.mp ord i j hi hj lt
  · obtain ⟨k,eq⟩:=(sorted_cells_member x h _).mp (List.getElem_mem hi)
    rw [←eq,scalar_cell_key]
    have ub:=cell_key_under_sentinel (source_key_in_grid h (x k) (rad k));linarith
  · omega
  · rfl

theorem padded_keys_integral {n:ℕ} (x:Fin n→ℂ) (h i:ℕ) (hi:i<n):
    ∃ k:Fin n,paddedCellKeys x h i=(cellCode h (sourceKey (cellWidth h) (x k)):ℝ) ∧
      payload ((sortedCells x h)[i]'((sorted_cells_length x h).symm ▸ hi))=(k.val:ℝ):=by
  have low:i<(sortedCells x h).length:=by simpa [sorted_cells_length] using hi
  obtain ⟨k,eq⟩:=(sorted_cells_member x h (sortedCells x h)[i]).mp (List.getElem_mem low)
  refine ⟨k,?_,?_⟩
  · rw [paddedCellKeys,dif_pos low,←eq,scalar_cell_key]
  · rw [←eq];rfl

theorem physical_sorted_leaf_values {n:ℕ} (x:Fin n→ℂ) (h ptr:ℕ) (mem:ℕ→ℝ)
    (rows:ReadsRows mem ptr (sortedCells x h)) (j:ℕ):
    physicalLeafValue n ptr ((2:ℝ)^h) mem j=paddedCellKeys x h j:=by
  unfold physicalLeafValue paddedCellKeys
  by_cases low:j<n
  · have cap:j<(sortedCells x h).length:=by simpa [sorted_cells_length] using low
    rw [if_pos low,dif_pos cap]
    have read:=NLARootBatch.PrecisionGroups.read_stored_row mem ptr (sortedCells x h) j cap rows
    have v:=congrArg key read
    have w:=congrArg label read
    rw [read_key] at v;rw [read_label] at w
    simp [scalarCellKey,v,w]
  · have cap:¬j<(sortedCells x h).length:=by simpa [sorted_cells_length] using low
    rw [if_neg low,dif_neg cap]
end NLARootBatch.MomentGeometry
end
