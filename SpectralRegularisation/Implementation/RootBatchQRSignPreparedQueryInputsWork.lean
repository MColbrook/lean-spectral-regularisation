module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupQueryStepWork
public import SpectralRegularisation.Implementation.RootBatchQRSignStartCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
/-- The two per-basis caches and the preserved sign words in their post-sign arenas. -/
structure PreparedSignQuery {n : ℕ} (a : MachineState) (level : Fin n→ℕ) (side : Bool) (X W : CMatrix n) (poles : Fin n→ℂ)
    (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) : Prop where
  dim : a.indices 180000=n
  count : a.indices 180012=groupCount (orderedLevel level)
  view : SourceView n level X W poles frozen a
  directory_live : a.indices 180013+5*groupCount (orderedLevel level)≤a.indices 31
  directory : ∀ g,StoredRun (orderedLevel level) (a.indices 180013) g a.memory
  caches : ∀ g : Fin (groupCount (orderedLevel level)),let base:=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g)
    OriginalCacheAt a.memory base level side X W g ∧ signCacheTop base n (groupSize (orderedLevel level) g)≤a.indices 31
  rawSign : ∀ j<n,a.memory (a.indices (queryRawPort side)+j)=sig.memory (raw side+j)
  nominal : a.memory (a.indices (queryNomPort side))=sig.memory (nom side)
  raw_live : a.indices (queryRawPort side)+n≤a.indices 31
  nom_live : a.indices (queryNomPort side)<a.indices 31

theorem ready_to_query {n : ℕ} {a : MachineState} (pc : a.pc=0) {level : Fin n→ℕ} {side : Bool}
    {X W : CMatrix n} {poles : Fin n→ℂ} {frozen : ℕ} {sig : MachineState} {raw nom : Bool→ℕ}
    (h : PreparedSignQuery a level side X W poles frozen sig raw nom) :
    let c : MachineState:={signStartedQuery side a with pc:=0}
    SignQueryInputs c level side X W poles frozen sig raw nom ∧ c.indices 181220=0 ∧ c.indices 180012=groupCount (orderedLevel level) ∧ c.indices 181239=1:=by
  intro c
  obtain ⟨_,_,zero,one,cache,rs,ns,ds,_,fr,me,_,ix⟩:=start_signed_query side a pc
  have dp : c.indices 180013=a.indices 180013:=ix 180013 (by cases side <;> decide)
  have dim : c.indices 180000=n:=(ix 180000 (by cases side <;> decide)).trans h.dim
  have mem : c.memory=a.memory:=me
  have dst : c.indices 179013=a.indices 31:=ds
  have cap : c.indices 31=a.indices 31+2*n:=fr.trans (by rw [h.dim])
  refine ⟨⟨dim,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,zero,(ix 180012 (by cases side <;> decide)).trans h.count,one⟩
  · apply h.view.transport (by rw [cap];have:=h.view.live;omega) (fun x _=>congrFun mem x)
    intro k hk;apply ix;cases side <;> simp [queryCoordinatePort] at hk ⊢ <;> omega
  · rw [dst];exact h.view.live
  · rw [dp,dst];exact h.directory_live
  · intro g;rw [dp,mem];exact h.directory g
  · intro g base
    have base' : base=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g):=by
      change signGroupArena (c.indices 179050) _ _ _=_;rw [show c.indices 179050=a.indices (referenceSignCachePort side) from cache]
    rw [base',mem,dst];exact h.caches g
  · intro j hj;rw [mem,show c.indices 179007=a.indices (queryRawPort side) from rs];exact h.rawSign j hj
  · rw [mem,show c.indices 179008=a.indices (queryNomPort side) from ns];exact h.nominal
  · rw [dst,show c.indices 179007=a.indices (queryRawPort side) from rs];exact h.raw_live
  · rw [dst,show c.indices 179008=a.indices (queryNomPort side) from ns];exact h.nom_live
  · rw [dst,cap]
end NLARootBatch.Packed
end
