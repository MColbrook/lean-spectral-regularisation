module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupCachedBuildWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupCacheClockWork
public import SpectralRegularisation.Implementation.RootBatchQRSignBeginAllGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signPrepareOrientation (side : Bool):=sequenceProgram signBeginCache (signBuildAll side)

theorem prepare_original_orientation {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    a.indices 180000=p.n → SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 180013+5*p.n≤a.indices 31 → (∀ g,StoredRun lev (a.indices 180013) g a.memory) → a.indices 180012=groupCount lev →
    ∃ t f,execute (signPrepareOrientation side) t a=some f ∧ Halted (signPrepareOrientation side) f ∧ t≤260000*p.n^2*p.L ∧
      f.indices 179050=a.indices 31 ∧ f.indices 31=signGroupArena (a.indices 31) p.n (groupCount lev) p.n ∧
      (∀ g : Fin (groupCount lev),let base:=signGroupArena (a.indices 31) p.n g.val (runStart lev g)
        OriginalCacheAt f.memory base level side (physicalX p.n ref) (physicalW p.n ref) g ∧ signCacheTop base p.n (groupSize lev g)≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀ k,k∈[114003,114352,120002,120003,120004,180000,180012,180013] → f.indices k=a.indices k:=by
  intro level lev dim view live directory count
  obtain ⟨go,hg,start,one,root,mem,_,ix⟩:=begin_sign_cache a pc
  let c:={signBegunCache a with pc:=0}
  have cc (k : ℕ) (h0 : k≠181220) (h1 : k≠181239) (h2 : k≠179050) : c.indices k=a.indices k:=ix k h0 h1 h2
  have cm : c.memory=a.memory:=mem
  have cap : c.indices 31=a.indices 31:=cc _ (by decide) (by decide) (by decide)
  have ptr : c.indices 180013=a.indices 180013:=cc _ (by decide) (by decide) (by decide)
  have source : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    view.transport (by rw [cap];exact view.live) (fun x _=>congrFun cm x) (by intro k hk;apply cc <;> simp at hk <;> omega)
  have nc:=count_le_dimension lev
  obtain ⟨v,f,ex,hh,ct,_,last,data,fr,ports⟩:=build_all_signed_caches obs flag side c rfl frozen
    ((cc _ (by decide) (by decide) (by decide)).trans dim) source (by change c.indices 180013+5*groupCount lev≤c.indices 31;rw [ptr,cap];omega)
    (by intro g;rw [ptr,cm];exact directory g) start ((cc _ (by decide) (by decide) (by decide)).trans count) one
  have d : p.n≤2^p.L:=by exact_mod_cast (level_floors p).1
  have sum : (∑ i,2^(lev i))≤322*p.n*p.L:=by
    rw [show (∑ i,2^(lev i))=∑ i,2^(level i) from Equiv.sum_comp (sortedPermutation level) (fun i:Fin p.n=>(2:ℕ)^(level i))]
    exact (observed_batch_precision obs flag).1
  have price:=observed_cache_build_clock lev (by have:=p.order;omega) p.level_positive d sum
  have vt : v≤cachePricePrefix lev (groupCount lev)+1:=ct
  have positive : 0<p.n^2*p.L:=by have:=p.order;have:=p.level_positive;positivity
  rw [cap] at last data fr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by nlinarith,
    (ports _ (by decide) (by decide)).trans root,last,data,?_,?_⟩
  · intro x hx;exact (fr x hx).trans (congrFun cm x)
  · intro k hk;apply (ports k ?_ ?_).trans (cc k (by simp at hk;omega) (by simp at hk;omega) (by simp at hk;omega))
    · simp [signPersistentPorts] at hk ⊢;omega
    · simp at hk;omega
end NLARootBatch.Packed
end
