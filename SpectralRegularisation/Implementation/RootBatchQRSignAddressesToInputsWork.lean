module

public import SpectralRegularisation.Implementation.RootBatchQRSignPermanentAddressWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPreparedQueryInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootBatch.ReferenceTransport
structure OriginalReferenceCaches {n : ℕ} (a : MachineState) (level : Fin n→ℕ) (X W : CMatrix n) (poles : Fin n→ℂ) (frozen : ℕ):Prop where
  dim : a.indices 180000=n
  count : a.indices 180012=groupCount (orderedLevel level)
  view : SourceView n level X W poles frozen a
  dir_live : a.indices 180013+5*groupCount (orderedLevel level)≤a.indices 31
  directory : ∀ g,StoredRun (orderedLevel level) (a.indices 180013) g a.memory
  bank : ∀ side:Bool,∀ g:Fin (groupCount (orderedLevel level)),let base:=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g)
    OriginalCacheAt a.memory base level side X W g ∧ signCacheTop base n (groupSize (orderedLevel level) g)≤a.indices 31

theorem address_prepares_observed_signs {n m : ℕ} {a : MachineState} (pc : a.pc=0) {level : Fin n→ℕ}
    {X W : CMatrix n} {poles : Fin n→ℂ} {frozen : ℕ} (h : OriginalReferenceCaches a level X W poles frozen)
    (dim : a.indices 177003=n) (amount : a.indices 177004=m) (positive:0<n):
    let raw:=rawBase m n (a.indices 177002)
    let nom:=nomBase m n (a.indices 177002)
    let c : MachineState:={signAddressed a with pc:=0}
    (∀ side:Bool,PreparedSignQuery c level side X W poles frozen a raw nom) ∧
    (∀ side:Bool,∀ j<n,c.memory (c.indices (queryNomPort side)+j)=a.memory (nom side+j) ∧ c.indices (queryNomPort side)+j<c.indices 31):=by
  intro raw nom c
  obtain ⟨_,_,rL,rR,nL,nR,fr,me,_,ports⟩:=sign_addresses a pc m n amount dim
  have cap : c.indices 31=a.indices 31+nom true+n:=fr
  have mem : c.memory=a.memory:=me
  have old : a.indices 31≤c.indices 31:=by omega
  have nd : c.indices 180000=n:=(ports 180000 (by decide) (by decide) (by decide) (by decide)).trans h.dim
  have dp : c.indices 180013=a.indices 180013:=ports 180013 (by decide) (by decide) (by decide) (by decide)
  have rawp (side:Bool):c.indices (queryRawPort side)=raw side:=by cases side <;> first | exact rL | exact rR
  have nomp (side:Bool):c.indices (queryNomPort side)=nom side:=by cases side <;> first | exact nL | exact nR
  have nominalMax (side:Bool):nom side≤nom true:=by cases side <;> simp [nom,nomBase] <;> omega
  have rawMax (side:Bool):raw side≤nom true:=by
    cases side <;> simp [nom,raw,rawBase,nomBase,outerSignBase,twoPassLeftBase,twoPassRightBase,scaledOutputBase] <;> omega
  constructor
  · intro side
    refine ⟨nd,(ports 180012 (by decide) (by decide) (by decide) (by decide)).trans h.count,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply h.view.transport (h.view.live.trans old) (fun x _=>congrFun mem x)
      intro k hk;apply ports <;> simp at hk <;> omega
    · rw [dp];exact h.dir_live.trans old
    · intro g;rw [dp,mem];exact h.directory g
    · intro g base
      have cp : c.indices (referenceSignCachePort side)=a.indices (referenceSignCachePort side):=by
        apply ports <;> cases side <;> decide
      have eq : base=signGroupArena (a.indices (referenceSignCachePort side)) n g.val (runStart (orderedLevel level) g):=by dsimp [base];rw [cp]
      rw [eq,mem];obtain ⟨cache,lim⟩:=h.bank side g;exact ⟨cache,lim.trans old⟩
    · intro j _;rw [rawp,mem]
    · rw [nomp,mem]
    · rw [rawp,cap];have:=rawMax side;omega
    · rw [nomp,cap];have:=nominalMax side;omega
  · intro side j hj;rw [nomp,mem,cap];have:=nominalMax side;exact ⟨rfl,by omega⟩
end NLARootBatch.Packed
end
