module

public import SpectralRegularisation.Implementation.RootBatchQRSignCachesFromBatchExitWork
public import SpectralRegularisation.Implementation.RootBatchProtectedMeasuredSceneWork
public import SpectralRegularisation.Implementation.RootBatchPersistentSignGroupDirectoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.MomentConstruction NLARootBatch.LaneGuard
def signSetupSaves:List ℕ:=[90000,91010,106180,107700,107710,118000,120001,130800,130801,130802,130803,130804,131141,131202,183049,
  185150,185151,186203,186230,186231,187460,187461,187462,187463,187464,187465,187466,190302,190379]
def signSetupOnGrams:=protect signPrepareReferencePair signSetupSaves
theorem sign_setup_saves {p:Parameters}{A base:CMatrix p.n}{j F:ℕ}{ref ready sel a:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(pc:a.pc=0):
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lv:=orderedLevel level
    a.indices 180000=p.n → SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) F a →
    SignGroupDirectory lv a →
    ∃t f,execute signSetupOnGrams t a=some f ∧ Halted signSetupOnGrams f ∧ t≤520000*p.n^2*p.L+7+7*signSetupSaves.length ∧
      OriginalReferenceCaches f level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) F ∧
      SignGroupDirectory lv f ∧ f.indices 179060=a.indices 31 ∧ f.indices 179061=signGroupArena (a.indices 31) p.n (groupCount lv) p.n ∧
      f.indices 31=signGroupArena (f.indices 179061) p.n (groupCount lv) p.n ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀k,k∈signSetupSaves → f.indices k=a.indices k ∧ f.registers k=a.registers k) ∧
      ∀ k,k∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041] → f.indices k=a.indices k:=by
  intro level lv dim src dir
  obtain ⟨u,b,eb,hb,ct,start,next,top,bank,mem,ports⟩:=prepare_both_sign_arenas obs flag a pc F dim src dir.span dir.rows dir.count
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  have small(i:ℕ)(hi:i∈signSetupSaves):i<220000:=by simp only [signSetupSaves,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  obtain ⟨f,ef,hf,mem2,ix,re⟩:=protect_many (s:=a) (by rwa [reset]) hb signSetupSaves small
  rw [reset] at ef
  have port (k:ℕ) (hk:k∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041]):
      f.indices k=a.indices k:=by
    have lo:k<220000:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;omega
    rw [ix k lo,ports k hk];simp
  have stored (k:ℕ)(hk:k∈signSetupSaves):f.indices k=a.indices k ∧ f.registers k=a.registers k:=by
    simp only [ix k (small _ hk),re k (small _ hk),if_pos hk,true_and]
  have front:f.indices 31=b.indices 31:=by simpa only [if_neg (show 31∉signSetupSaves by decide)] using ix 31 (by decide)
  have arena0:f.indices 179060=b.indices 179060:=by simpa only [if_neg (show 179060∉signSetupSaves by decide)] using ix 179060 (by decide)
  have arena1:f.indices 179061=b.indices 179061:=by simpa only [if_neg (show 179061∉signSetupSaves by decide)] using ix 179061 (by decide)
  have grown:a.indices 31≤f.indices 31:=by rw [front,top,next];unfold signGroupArena;omega
  have mask:∀x,x<a.indices 31 → f.memory x=a.memory x:=fun x hx=>(congrFun mem2 x).trans (mem x hx)
  have dv:=dir.retain (port _ (by decide)) (port _ (by decide)) grown mask
  have source:=src.transport (src.live.trans grown) (fun x hx=>mask x (hx.trans_le src.live)) (fun k hk=>port k (by simp at hk ⊢;omega))
  refine ⟨_,f,ef,hf,by omega,⟨(port 180000 (by decide)).trans dim,dv.count,source,?_,dv.rows,?_⟩,dv,arena0.trans start,arena1.trans next,
    front.trans (top.trans (by rw [arena1])),mask,stored,port⟩
  · change f.indices 180013+5*groupCount lv≤f.indices 31;have n:=count_le_dimension lv;have dh:=dv.span;omega
  · intro side g
    have slot:f.indices (referenceSignCachePort side)=b.indices (referenceSignCachePort side):=by cases side <;> first |exact arena0|exact arena1
    dsimp only
    rw [slot,mem2,front]
    exact bank side g
end NLARootBatch.Packed
end
