module

public import SpectralRegularisation.Implementation.RootBatchQRSignKeepOriginalOrientationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signPrepareReferencePair:=sequenceProgram (signKeepOrientation false) (signKeepOrientation true)

theorem prepare_both_sign_arenas {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    a.indices 180000=p.n → SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 180013+5*p.n≤a.indices 31 → (∀ g,StoredRun lev (a.indices 180013) g a.memory) → a.indices 180012=groupCount lev →
    ∃ t f,execute signPrepareReferencePair t a=some f ∧ Halted signPrepareReferencePair f ∧ t≤520000*p.n^2*p.L+7 ∧
      f.indices 179060=a.indices 31 ∧ f.indices 179061=signGroupArena (a.indices 31) p.n (groupCount lev) p.n ∧
      f.indices 31=signGroupArena (f.indices 179061) p.n (groupCount lev) p.n ∧
      (∀ side:Bool,∀ g : Fin (groupCount lev),let base:=signGroupArena (f.indices (referenceSignCachePort side)) p.n g.val (runStart lev g)
        OriginalCacheAt f.memory base level side (physicalX p.n ref) (physicalW p.n ref) g ∧ signCacheTop base p.n (groupSize lev g)≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041] → f.indices k=a.indices k:=by
  intro level lev dim src span dir count
  obtain ⟨u,h,go,hg,ct,p0,top0,c0,mem0,f0,b0⟩:=keep_original_orientation obs flag false a pc frozen dim src span dir count
  let c:={h with pc:=0}
  have up : a.indices 31≤c.indices 31:=by change _≤h.indices 31;rw [top0];unfold signGroupArena;omega
  have orig : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    src.transport (src.live.trans up) (fun x hx=>mem0 x (hx.trans_le src.live)) (by intro k hk;apply f0;simp at hk ⊢;omega)
  have ptr : c.indices 180013=a.indices 180013:=f0 _ (by decide)
  have room : a.indices 180013+5*groupCount lev≤a.indices 31:=by have:=count_le_dimension lev;omega
  obtain ⟨v,f,ex,stop,vt,p1,top1,c1,mem1,f1,b1⟩:=keep_original_orientation obs flag true c rfl frozen
    ((f0 _ (by decide)).trans dim) orig (by rw [ptr];exact span.trans up)
    (by intro g;rw [ptr];exact sign_stored_run_frame lev _ _ g room mem0 (dir g)) ((f0 _ (by decide)).trans count)
  have leftPtr : f.indices 179060=a.indices 31:=(b1 _ (by decide) (by decide)).trans p0
  have rightPtr : f.indices 179061=c.indices 31:=p1
  have endroom : c.indices 31≤f.indices 31:=by rw [top1];unfold signGroupArena;omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ stop,by nlinarith,leftPtr,rightPtr.trans top0,?_,?_,?_,?_⟩
  · change f.indices 31=signGroupArena (f.indices 179061) p.n (groupCount lev) p.n;rw [rightPtr];exact top1
  · intro side g base;cases side
    · have qb : base=signGroupArena (a.indices 31) p.n g.val (runStart lev g):=by change signGroupArena (f.indices 179060) _ _ _=_;rw [leftPtr]
      rw [qb];obtain ⟨cg,lim⟩:=c0 g;exact ⟨cg.retain (fun x _ hx=>mem1 _ (hx.trans_le lim)),lim.trans endroom⟩
    · have qb : base=signGroupArena (c.indices 31) p.n g.val (runStart lev g):=by change signGroupArena (f.indices 179061) _ _ _=_;rw [rightPtr]
      rw [qb];exact c1 g
  · intro x hx;exact (mem1 x (hx.trans_le up)).trans (mem0 x hx)
  · intro k hk
    by_cases low : k∈[114003,114352,120002,120003,120004,180000,180012,180013]
    · exact (f1 _ low).trans (f0 _ low)
    · have bank : k∈[178110,178111,178240,178241,179060,179061,183040,183041]:=by simp at hk low ⊢;omega
      exact (b1 _ bank (by simp [referenceSignCachePort] at hk ⊢;omega)).trans (b0 _ bank (by simp [referenceSignCachePort] at hk ⊢;omega))
end NLARootBatch.Packed
end
