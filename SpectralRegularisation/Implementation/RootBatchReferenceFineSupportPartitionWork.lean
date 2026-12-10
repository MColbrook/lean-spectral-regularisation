module

public import SpectralRegularisation.Implementation.RootBatchReferenceRectangleListsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAcceptedCellsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLocateTargetCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

theorem finer_cell_in_window {n h k:ℕ} {x:Fin n→ℂ} {I:GridKey} {a:MachineState}
    (rect:RectangleLists x h I a) (depth:h≤k) {i j:Fin n}
    (old:i∈rect.rows) (same:sourceKey (cellWidth k) (x i)=sourceKey (cellWidth k) (x j)):
    j∈rect.rows:=by
  apply (rect.rowKeys j).mpr
  have eq:=ancestor_key depth same
  have hit:sourceKey (cellWidth h) (x i)∈neighbors 40 I:=(rect.rowKeys i).mp old
  exact eq ▸ hit

theorem first_fine_representative {n h k l u:ℕ} {x:Fin n→ℂ} {I J:GridKey} {a:MachineState}
    (rect:RectangleLists x h I a) (depth:h≤k) (r:LocatedRange x k J l u)
    (i:Fin n) (old:i∈rect.rows) (key:sourceKey (cellWidth k) (x i)=J):
    ∃! j:Fin n,j∈rect.rows ∧ sourceKey (cellWidth k) (x j)=J ∧ ((spatialPermutation x k).symm j).val=l:=by
  have hit:l<u:=r.occupied.mpr ⟨i,key⟩
  let f:Fin n:=⟨l,lt_of_lt_of_le hit r.cap⟩
  let j:=spatialPermutation x k f
  have start:sourceKey (cellWidth k) (x j)=J:=(r.exactly f).mp ⟨le_rfl,hit⟩
  refine ⟨j,⟨finer_cell_in_window rect depth old (key.trans start.symm),start,?_⟩,?_⟩
  · simp [j,f]
  · intro y hy
    apply (spatialPermutation x k).symm.injective
    apply Fin.ext
    simpa [j,f] using hy.2.2

theorem fine_support_partition {n h k:ℕ} {x:Fin n→ℂ} {I:GridKey} {a:MachineState}
    (rect:RectangleLists x h I a) (depth:h≤k):
    let key:=fun i:Fin n=>sourceKey (cellWidth k) (x i)
    let cells:=rect.rows.toFinset.image key
    ∑ J ∈ cells, (Finset.univ.filter (fun i:Fin n=>key i=J)).card = rect.rows.length:=by
  classical
  intro key cells
  have filter_eq (J:GridKey) (inside:J∈cells):
      Finset.univ.filter (fun i:Fin n=>key i=J)=rect.rows.toFinset.filter (fun i=>key i=J):=by
    obtain ⟨i,hi,ident⟩:=Finset.mem_image.mp inside
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · intro belongs
      exact ⟨finer_cell_in_window rect depth (List.mem_toFinset.mp hi) (ident.trans belongs.symm),belongs⟩
    · exact And.right
  calc
    _ = ∑ J ∈ cells,(rect.rows.toFinset.filter (fun i=>key i=J)).card := by
      apply Finset.sum_congr rfl
      intro J hit
      rw [filter_eq J hit]
    _ = rect.rows.toFinset.card := by
      exact Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩) |>.symm
    _ = rect.rows.length := List.toFinset_card_of_nodup rect.rowUnique
end NLARootBatch.MomentGeometry
end
