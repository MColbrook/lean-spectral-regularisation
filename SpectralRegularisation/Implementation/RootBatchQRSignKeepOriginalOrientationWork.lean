module

public import SpectralRegularisation.Implementation.RootBatchQRSignOrientationBankWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signKeepOrientation (side : Bool):=sequenceProgram (signPrepareOrientation side) (signSaveCache side)

theorem keep_original_orientation {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    a.indices 180000=p.n → SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 180013+5*p.n≤a.indices 31 → (∀ g,StoredRun lev (a.indices 180013) g a.memory) → a.indices 180012=groupCount lev →
    ∃ t f,execute (signKeepOrientation side) t a=some f ∧ Halted (signKeepOrientation side) f ∧ t≤260000*p.n^2*p.L+3 ∧
      f.indices (referenceSignCachePort side)=a.indices 31 ∧ f.indices 31=signGroupArena (a.indices 31) p.n (groupCount lev) p.n ∧
      (∀ g : Fin (groupCount lev),let base:=signGroupArena (a.indices 31) p.n g.val (runStart lev g)
        OriginalCacheAt f.memory base level side (physicalX p.n ref) (physicalW p.n ref) g ∧ signCacheTop base p.n (groupSize lev g)≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,k∈[114003,114352,120002,120003,120004,180000,180012,180013] → f.indices k=a.indices k) ∧
      ∀ k,k∈[178110,178111,178240,178241,179060,179061,183040,183041] → k≠referenceSignCachePort side → f.indices k=a.indices k:=by
  intro level lev dim src span dir count
  obtain ⟨u,h,go,hg,ct,root,top,data,old,ctrl⟩:=prepare_original_orientation obs flag side a pc frozen dim src span dir count
  let c:={h with pc:=0}
  obtain ⟨ex,hh,pointer,mem,_,frame⟩:=save_sign_cache_port side c rfl
  have maxidx : (NLANaturalIndexCode.run (signSaveCacheArgs side) c).indices 31=c.indices 31:=frame _ (by decide) (by cases side <;> decide)
  have banks:=prepare_orientation_bank_frame side go
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,pointer.trans root,maxidx.trans top,?_,?_,?_,?_⟩
  · intro g;obtain ⟨cache,limit⟩:=data g; exact ⟨cache.retain (fun x _ _=>congrFun mem x),limit.trans_eq maxidx.symm⟩
  · intro x hx;exact (congrFun mem x).trans (old x hx)
  · intro k hk;exact (frame _ (by simp at hk;omega) (by cases side <;> simp [referenceSignCachePort] at hk ⊢ <;> omega)).trans (ctrl k hk)
  · intro k hk ne;exact (frame _ (by simp at hk;omega) ne).trans (banks k hk)
end NLARootBatch.Packed
end
