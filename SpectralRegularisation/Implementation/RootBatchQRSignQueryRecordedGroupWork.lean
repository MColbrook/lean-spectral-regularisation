module

public import SpectralRegularisation.Implementation.RootBatchQRSignUseObservedCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signQueryDirectoryGroup (side : Bool):=sequenceProgram signLoadRun (signUseCacheGroup side)
def signRunUsePrice {n : ℕ} (lev : Fin n→ℕ) (g : Fin (groupCount lev)):=signLoadPrice lev g+1+signUsePrice n (groupSize lev g) (2^groupLevel lev g)

theorem query_recorded_group {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank p.n sig raw nom) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),
    let m:=groupSize lev g
    let base:=signGroupArena (a.indices 179050) p.n g.val (runStart lev g)
    SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 181220=g.val → a.indices 180000=p.n → StoredRun lev (a.indices 180013) g a.memory →
    OriginalCacheAt a.memory base level side (physicalX p.n ref) (physicalW p.n ref) g → signCacheTop base p.n m≤a.indices 31 →
    (∀ j<p.n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) → a.memory (a.indices 179008)=sig.memory (nom side) →
    a.indices 179007+p.n≤a.indices 31 → a.indices 179008<a.indices 31 → frozen≤a.indices 179013 → a.indices 179013+2*p.n≤a.indices 31 →
    ∃ t f,execute (signQueryDirectoryGroup side) t a=some f ∧ Halted (signQueryDirectoryGroup side) f ∧ t≤signRunUsePrice lev g ∧
      (∀ i:Fin m,∀ part:Bool,f.memory (signPairAt (a.indices 179013) (signLabelInGroup level g i)+(if part then 1 else 0))=
        signReferenceSum sig nom side part (physicalX p.n ref) (physicalW p.n ref) level (signLabelInGroup level g i)) ∧
      (∀ x,(∀ i:Fin m,x≠signPairAt (a.indices 179013) (signLabelInGroup level g i) ∧ x≠signPairAt (a.indices 179013) (signLabelInGroup level g i)+1) →
        (x<a.indices 31 ∨ a.indices 31+2*m≤x) → f.memory x=a.memory x) ∧ f.indices 31=a.indices 31:=by
  intro level lev g m base view rank dim row stored room signs nominal rawLive nomLive frozenLive destLive
  obtain ⟨u,h,go,hg,ct,nd,mt,start,bits,sort,group,mem,front,ports⟩:=sign_run_from_directory lev g a pc rank dim row
  let c:={h with pc:=0}
  have cap : c.indices 31=a.indices 31:=front
  have cm : c.memory=a.memory:=mem
  have dst : c.indices 179013=a.indices 179013:=ports _ (by decide)
  have rawp : c.indices 179007=a.indices 179007:=ports _ (by decide)
  have nomp : c.indices 179008=a.indices 179008:=ports _ (by decide)
  have base' : cacheRunBase c=base:=by
    unfold cacheRunBase base;rw [show c.indices 179050=a.indices 179050 from ports _ (by decide),show c.indices 179000=p.n from nd,
      show c.indices 179051=g.val from group,show c.indices 179010=runStart lev g from start]
  have src : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    view.transport (by rw [cap];exact view.live) (fun x _=>congrFun cm x) (by intro k hk;apply ports;simp at hk ⊢;omega)
  have table : c.indices 179012=c.indices 114352:=sort.trans (ports _ (by decide)).symm
  obtain ⟨v,f,run,hh,vt,words,out,fc⟩:=use_observed_cache obs flag side c rfl frozen sig raw nom sg g src nd mt bits start table
    (by rwa [dst]) (by rw [cm,base'];exact stored) (by rw [base',cap];exact room) (by intro j hj;rw [cm,rawp];exact signs j hj)
    (by rwa [cm,nomp]) (by rwa [rawp,cap]) (by rwa [nomp,cap]) (by rwa [dst,cap])
  have time : v≤signUsePrice p.n m (2^groupLevel lev g):=vt
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by unfold signRunUsePrice;exact Nat.add_le_add (Nat.add_le_add_right ct 1) time,?_,?_,fc.trans cap⟩
  · intro i part;change f.memory _=_;rw [←dst];exact words i part
  · intro x outside safe;apply Eq.trans (out x _ _) (congrFun cm x)
    · rw [dst];exact outside
    · rw [cap];exact safe
end NLARootBatch.Packed
end
