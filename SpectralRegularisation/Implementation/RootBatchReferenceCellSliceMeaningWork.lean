module

public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialPermutationWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAppendCellRangeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLAFastL1Record NLAFastL1RecordMemory
theorem sorted_key_matches {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (j:Fin n)
    (rad:∀ i,‖x i‖≤2) (valid:inGrid h I):
    paddedCellKeys x h j.val=(cellCode h I:ℝ) ↔ sourceKey (cellWidth h) (x (spatialPermutation x h j))=I:=by
  obtain ⟨key,_⟩:=spatial_sorted_fields x h j
  rw [key]
  constructor
  · intro equal
    apply cell_code_injective (source_key_in_grid h _ (rad _)) valid
    exact_mod_cast equal
  · intro eq;rw [eq]
theorem sorted_original_label {n:ℕ} (x:Fin n→ℂ) (h ptr:ℕ) (mem:ℕ→ℝ)
    (rows:ReadsRows mem ptr (sortedCells x h)) (j:Fin n):
    mem (ptr+3*j.val+2)=((spatialPermutation x h j).val:ℝ):=by
  have bound:j.val<(sortedCells x h).length:=by simpa [sorted_cells_length] using j.isLt
  have word:=congrArg payload (NLARootBatch.PrecisionGroups.read_stored_row mem ptr (sortedCells x h) j.val bound rows)
  rw [read_payload] at word
  exact word.trans (spatial_sorted_fields x h j).2

structure CellSlice {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (l u B:ℕ) (mem:ℕ→ℝ):Prop where
  ordered:l≤u
  fit:u≤n
  belongs:∀ j:Fin n, (l ≤ j.val ∧ j.val<u) ↔ sourceKey (cellWidth h) (x (spatialPermutation x h j))=I
  labels:∀ j:Fin n, l ≤ j.val → j.val<u → mem (B+(j.val-l))=((spatialPermutation x h j).val:ℝ)
theorem CellSlice.completeness {n:ℕ} {x:Fin n→ℂ} {h l u B:ℕ} {I:GridKey} {mem:ℕ→ℝ}
    (slice:CellSlice x h I l u B mem) (i:Fin n):
    sourceKey (cellWidth h) (x i)=I ↔
      ∃ j:Fin (u-l),mem (B+j.val)=(i.val:ℝ):=by
  constructor
  · intro member
    let k:=(spatialPermutation x h).symm i
    have old:spatialPermutation x h k=i:=(spatialPermutation x h).apply_symm_apply _
    have pair: l ≤ k.val ∧ k.val<u:=(slice.belongs k).mpr (by rw [old];exact member)
    refine ⟨⟨k.val-l,by omega⟩,?_⟩
    exact (slice.labels k pair.1 pair.2).trans (by rw [old])
  · rintro ⟨j,entry⟩
    have ofst:=j.isLt;have endpt:=slice.fit
    let k:Fin n:=⟨l+j.val,by omega⟩
    have inRange:l ≤ k.val ∧ k.val<u:=by dsimp [k];omega
    have eq:=slice.labels k inRange.1 inRange.2
    have dist:k.val-l=j.val:=by dsimp [k];omega
    rw [dist,entry] at eq
    have old:i=spatialPermutation x h k:=by apply Fin.ext;exact_mod_cast eq
    rw [old];exact (slice.belongs k).mp inRange
end NLARootBatch.MomentGeometry
end
