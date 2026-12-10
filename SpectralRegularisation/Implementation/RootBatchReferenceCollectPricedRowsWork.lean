module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedTargetOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchFrozenSelectedPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors

theorem assemble_priced_target_rows {n m r l:ℕ} (a:MachineState) (side:Bool)
    (D:SourceData n r l) (z:Fin m→ℂ) (rj:Fin m→Fin r) (lj:Fin m→Fin l) (P:Fin m→ℝ)
    (dim:a.indices 177003=n) (count:a.indices 177004=m)
    (safe:a.indices 177011+2≤a.indices (directionPanel side))
    (room:panelOffset (a.indices (directionPanel side)) n m≤a.indices 177027)
    (queries:a.indices 177010+2*m≤a.indices 177011) (w cap:ℕ)
    (records:∀ i:Fin m,∃ row:PaperRow n,row.Inputs (originalScene a side i.val) side ∧
      row.ReadSpans (originalScene a side i.val) side (a.indices 177011+2) ∧
      (if side then Nonempty (LeftSourceRow row D (z i) (lj i) (P i)) else Nonempty (RightSourceRow row D (z i) (rj i) (P i))) ∧ row.cost w≤cap) :
    ∃ rows:ℕ→PaperRow n,FrozenSelectedPanel a side rows m ∧
      ∀ i:Fin m,(if side then Nonempty (LeftSourceRow (rows i.val) D (z i) (lj i) (P i)) else Nonempty (RightSourceRow (rows i.val) D (z i) (rj i) (P i))) ∧ (rows i.val).cost w≤cap :=by
  classical
  let emptyG:SelectedGroup:=⟨0,0,0,0,fun _ _ _=>0,fun _ _ _=>0,0,fun _=>0⟩
  let empty:PaperRow n:=⟨0,0,fun _=>emptyG,fun _ _=>0,fun _=>0,fun _ _ _=>0,fun _=>0,fun _=>0,fun _=>0,0⟩
  let rows:=fun j:ℕ=>if h:j<m then (records ⟨j,h⟩).choose else empty
  have atRow(i:Fin m):rows i.val=(records i).choose:=by simp [rows,i.isLt]
  refine ⟨rows,⟨dim,count,safe,room,queries,?_,?_⟩,?_⟩
  · intro j hj;rw [show rows j=(records ⟨j,hj⟩).choose from atRow ⟨j,hj⟩];exact (records ⟨j,hj⟩).choose_spec.1
  · intro j hj;rw [show rows j=(records ⟨j,hj⟩).choose from atRow ⟨j,hj⟩];exact (records ⟨j,hj⟩).choose_spec.2.1
  · intro i;rw [atRow];exact (records i).choose_spec.2.2
end NLARootBatch.ReferenceTransport
end
