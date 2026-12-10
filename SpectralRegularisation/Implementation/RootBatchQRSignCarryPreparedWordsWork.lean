module

public import SpectralRegularisation.Implementation.RootBatchQRSignPreparedQueryInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
theorem PreparedSignQuery.transport {n : ℕ} {a f : MachineState} {level : Fin n→ℕ} {side : Bool}
    {X W : CMatrix n} {poles : Fin n→ℂ} {frozen : ℕ} {sig : MachineState} {raw nom : Bool→ℕ}
    (h : PreparedSignQuery a level side X W poles frozen sig raw nom)
    (front : a.indices 31≤f.indices 31) (mem : ∀ j,j<a.indices 31 → f.memory j=a.memory j)
    (ports : ∀ k,k∈[114003,114352,120002,120003,120004,180000,180012,180013,referenceSignCachePort side,queryRawPort side,queryNomPort side] → f.indices k=a.indices k):
    PreparedSignQuery f level side X W poles frozen sig raw nom:=by
  have dir:=ports 180013 (by simp)
  have rs:=ports (queryRawPort side) (by simp);have ns:=ports (queryNomPort side) (by simp)
  have bank:=ports (referenceSignCachePort side) (by simp)
  refine ⟨(ports _ (by simp)).trans h.dim,(ports _ (by simp)).trans h.count,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply h.view.transport (h.view.live.trans front) (fun x hx=>mem x (hx.trans_le h.view.live))
    intro k hk;apply ports;simp at hk ⊢;omega
  · rw [dir];exact h.directory_live.trans front
  · intro g;rw [dir];exact sign_stored_run_frame _ _ _ g h.directory_live mem (h.directory g)
  · intro g base;have b : base=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g):=by dsimp [base];rw [bank]
    rw [b];obtain ⟨old,span⟩:=h.caches g
    exact ⟨old.retain (fun x _ hx=>mem x (hx.trans_le span)),span.trans front⟩
  · intro j hj;rw [rs];apply (mem _ _).trans (h.rawSign j hj);have:=h.raw_live;omega
  · rw [ns];exact (mem _ h.nom_live).trans h.nominal
  · rw [rs];exact h.raw_live.trans front
  · rw [ns];exact h.nom_live.trans_le front
end NLARootBatch.Packed
end
