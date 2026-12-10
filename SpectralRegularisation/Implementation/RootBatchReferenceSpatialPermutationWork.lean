module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellKeysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLAFastL1Record
def gridRow {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n):Record:=cellRowRecord (sourceKey (cellWidth h) (x i)) i.val
def sortedGridRow {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (j:Fin n):Record:=(sortedCells x h)[j.val]'(by simpa [sorted_cells_length] using j.isLt)
def cellOrdinal {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (j:Fin n):Fin n:=
  Classical.choose ((sorted_cells_member x h (sortedGridRow x h j)).mp (List.getElem_mem _))
theorem cell_ordinal_row {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (j:Fin n):
    gridRow x h (cellOrdinal x h j)=sortedGridRow x h j:=
  Classical.choose_spec ((sorted_cells_member x h (sortedGridRow x h j)).mp (List.getElem_mem _))
theorem grid_row_injective {n:ℕ} (x:Fin n→ℂ) (h:ℕ):Function.Injective (gridRow x h):=by
  intro i j eq
  have pay:=congrArg payload eq
  change (i.val:ℝ)=(j.val:ℝ) at pay;apply Fin.ext;exact_mod_cast pay
theorem cell_ordinal_surjective {n:ℕ} (x:Fin n→ℂ) (h:ℕ):Function.Surjective (cellOrdinal x h):=by
  intro i
  have member:gridRow x h i∈sortedCells x h:=(sorted_cells_member x h _).mpr ⟨i,rfl⟩
  obtain ⟨j,eq⟩:=List.mem_iff_get.mp member
  let k:Fin n:=⟨j.val,by simpa [sorted_cells_length] using j.isLt⟩
  refine ⟨k,grid_row_injective x h ((cell_ordinal_row x h k).trans ?_)⟩
  exact eq
def spatialPermutation {n:ℕ} (x:Fin n→ℂ) (h:ℕ):Equiv.Perm (Fin n):=
  Equiv.ofBijective (cellOrdinal x h) ⟨Finite.injective_iff_surjective.mpr (cell_ordinal_surjective x h),cell_ordinal_surjective x h⟩

theorem spatial_sorted_fields {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (j:Fin n):
    let i:=spatialPermutation x h j
    paddedCellKeys x h j.val=(cellCode h (sourceKey (cellWidth h) (x i)):ℝ) ∧
      payload (sortedGridRow x h j)=(i.val:ℝ):=by
  intro i
  have row:gridRow x h i=sortedGridRow x h j:=cell_ordinal_row x h j
  constructor
  · have bound:j.val<(sortedCells x h).length:=by simpa [sorted_cells_length] using j.isLt
    unfold paddedCellKeys;rw [dif_pos bound]
    change scalarCellKey h (sortedGridRow x h j)=_
    rw [←row];exact scalar_cell_key x h i
  · rw [←row];rfl
end NLARootBatch.MomentGeometry
end
