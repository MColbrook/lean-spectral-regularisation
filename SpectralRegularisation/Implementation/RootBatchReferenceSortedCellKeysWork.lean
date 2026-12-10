module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortCellRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialCodeWork
public import SpectralRegularisation.Implementation.FastL1KeyLabelOrderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLAFastL1Record NLAFastL1RecordMemory NLAFastL1KeyLabelOrder

def sortedCells {n:ℕ} (x:Fin n→ℂ) (h:ℕ):List Record:=(cellRows x h).mergeSort (fun u v=>decide (u≤v))
def scalarCellKey (h:ℕ) (rec:Record):ℝ:=key rec*(2:ℝ)^h+label rec

theorem sorted_cells_length {n:ℕ} (x:Fin n→ℂ) (h:ℕ):(sortedCells x h).length=n:=by
  simp [sortedCells,cellRows]
theorem sorted_cells_member {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (row:Record):
    row∈sortedCells x h ↔ ∃ i:Fin n,cellRowRecord (sourceKey (cellWidth h) (x i)) i.val=row:=by
  change row∈(cellRows x h).mergeSort _ ↔ _
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp [cellRows]
theorem scalar_cell_key {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n):
    scalarCellKey h (cellRowRecord (sourceKey (cellWidth h) (x i)) i.val)=
      (cellCode h (sourceKey (cellWidth h) (x i)):ℝ):=by
  simp [scalarCellKey,cellRowRecord,cellCode,key,label,mkRecord]
theorem scalar_cell_order {h:ℕ} {I J:GridKey} (ii:inGrid h I) (jj:inGrid h J) (u v:ℕ)
    (order:cellRowRecord I u≤cellRowRecord J v):cellCode h I≤cellCode h J:=by
  rcases before_of_record_le _ _ order with early|⟨row,col⟩
  · change (I.1:ℝ)<(J.1:ℝ) at early
    have lt:I.1<J.1:=by exact_mod_cast early
    have up:I.1+1≤J.1:=by omega
    have t:=mul_le_mul_of_nonneg_right up (show 0≤(2:ℤ)^h by positivity)
    have ly:0≤J.2:=jj.2.2.1
    have uy:I.2<(2:ℤ)^h:=ii.2.2.2
    unfold cellCode;nlinarith
  · change (I.1:ℝ)=(J.1:ℝ) at row
    change (I.2:ℝ)≤(J.2:ℝ) at col
    have r:I.1=J.1:=by exact_mod_cast row
    have y:I.2≤J.2:=by exact_mod_cast col
    simp [cellCode,r,y]
theorem sorted_cell_code_order {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (rad:∀ i,‖x i‖≤2):
    (sortedCells x h).Pairwise (fun r s=>scalarCellKey h r≤scalarCellKey h s):=by
  let xs:=sortedCells x h
  have ord:xs.Pairwise (·≤·):=List.pairwise_mergeSort' (·≤·) (cellRows x h)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj earlier
  have le:=List.pairwise_iff_getElem.mp ord i j hi hj earlier
  obtain ⟨ii,ki⟩:=(sorted_cells_member x h xs[i]).mp (List.getElem_mem hi)
  obtain ⟨jj,kj⟩:=(sorted_cells_member x h xs[j]).mp (List.getElem_mem hj)
  rw [←ki,←kj] at le ⊢
  rw [scalar_cell_key,scalar_cell_key]
  exact_mod_cast scalar_cell_order (source_key_in_grid h (x ii) (rad ii)) (source_key_in_grid h (x jj) (rad jj)) ii.val jj.val le
end NLARootBatch.MomentGeometry
end
