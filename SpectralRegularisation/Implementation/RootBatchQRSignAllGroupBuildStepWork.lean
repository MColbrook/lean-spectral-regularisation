module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupScheduleWork
public import SpectralRegularisation.Implementation.RootBatchQRSignKeepDirectoryInputsWork
public import SpectralRegularisation.Implementation.RootBatchSelectedScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def signBuildAll (side : Bool):=code 181220 180012 181239 (signPrepareDirectoryGroup side)

structure SignCacheBuildProgress {n : ℕ} (a s : MachineState) (level : Fin n→ℕ) (side : Bool) (X W : CMatrix n) (j : ℕ) : Prop where
  control : ∀ k,k∈signPersistentPorts → k≠181220 → s.indices k=a.indices k
  prefixWords : ∀ x,x<a.indices 31 → s.memory x=a.memory x
  frontier : s.indices 31=signGroupArena (a.indices 31) n j (directoryCursor (orderedLevel level) j)
  cache : ∀ g : Fin (groupCount (orderedLevel level)),g.val<j →
    let base:=signGroupArena (a.indices 31) n g.val (runStart (orderedLevel level) g)
    OriginalCacheAt s.memory base level side X W g ∧ signCacheTop base n (groupSize (orderedLevel level) g)≤s.indices 31

theorem advance_sign_cache_round {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a s : MachineState) (frozen i : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    (dim : a.indices 180000=p.n) → (view : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a) →
    (live : a.indices 180013+5*groupCount lev≤a.indices 31) → (directory : ∀ g,StoredRun lev (a.indices 180013) g a.memory) →
    (inside : i<groupCount lev) → s.indices 181220=i → s.indices 180012=groupCount lev → s.indices 181239=1 →
    SignCacheBuildProgress a s level side (physicalX p.n ref) (physicalW p.n ref) i →
    ∃ t f,execute (signBuildAll side) t {s with pc:=1}=some f ∧
      cachePricePrefix lev i+t+2≤cachePricePrefix lev (i+1) ∧
      (signBuildAll side)[f.pc]?=some (.indexAdd 181220 181220 181239 0) ∧ f.indices 181220=i ∧ f.indices 180012=groupCount lev ∧ f.indices 181239=1 ∧
      SignCacheBuildProgress a (countedLoopBump f 181220 181239 0) level side (physicalX p.n ref) (physicalW p.n ref) (i+1):=by
  intro level lev dim view live directory inside rank count unit cur
  let g : Fin (groupCount lev):=⟨i,inside⟩
  let c:={s with pc:=0}
  have initial : a.indices 31≤s.indices 31:=by rw [cur.frontier];unfold signGroupArena;omega
  have src : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    view.transport (view.live.trans initial) (fun x hx=>cur.prefixWords x (hx.trans_le view.live)) (by
      intro k hk
      apply cur.control
      · simp [signPersistentPorts] at hk ⊢;omega
      · simp at hk;omega)
  have row : StoredRun lev (c.indices 180013) g c.memory:=by
    rw [show c.indices 180013=a.indices 180013 from cur.control _ (by decide) (by decide)]
    exact sign_stored_run_frame lev _ _ g live cur.prefixWords (directory g)
  obtain ⟨v,h,go,hh,ct,data,last,old⟩:=prepare_stored_reference_group obs flag side c rfl frozen g src rank ((cur.control _ (by decide) (by decide)).trans dim) row
  obtain ⟨ex,stop⟩:=kernel_execute 181220 180012 181239 (signPrepareDirectoryGroup side) {s with pc:=1} h rfl v go hh
  have ix:=prepare_group_persistent_ports side go
  have start : directoryCursor lev i=runStart lev g:=by simp [directoryCursor,inside,g]
  have cell : c.indices 31=signGroupArena (a.indices 31) p.n i (runStart lev g):=by change s.indices 31=_;rw [cur.frontier,start]
  have top : h.indices 31=signCacheTop (s.indices 31) p.n (groupSize lev g):=last
  have pulled : s.indices 31≤h.indices 31:=by rw [top];unfold signCacheTop;omega
  have total : h.indices 31=signGroupArena (a.indices 31) p.n (i+1) (directoryCursor lev (i+1)):=by
    rw [top,cur.frontier];exact cache_arena_after_run lev _ i inside
  have cost : v≤signLoadPrice lev g+1+signBuildCachePrice p.n (groupSize lev g) (2^groupLevel lev g):=ct
  refine ⟨_,_,ex,?_,stop,(ix _ (by decide)).trans rank,(ix _ (by decide)).trans count,(ix _ (by decide)).trans unit,⟨?_,?_,total,?_⟩⟩
  · rw [cache_price_step lev i inside];change _≤_+(signLoadPrice lev g+1+signBuildCachePrice p.n (groupSize lev g) (2^groupLevel lev g)+2);omega
  · intro k hk ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (ix k hk).trans (cur.control k hk ne)
  · intro x hx;exact (old x (by change x<s.indices 31;omega)).trans (cur.prefixWords x hx)
  · intro g' before grpBase
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ before) with yes|prior
    · have eq : g'=g:=Fin.ext yes
      subst g'
      have truth : OriginalCacheAt h.memory (c.indices 31) level side (physicalX p.n ref) (physicalW p.n ref) g:=data
      have lim : h.indices 31=signCacheTop (c.indices 31) p.n (groupSize lev g):=last
      rw [cell] at truth lim
      exact ⟨truth,lim.ge⟩
    · obtain ⟨previous,lim⟩:=cur.cache g' prior
      exact ⟨previous.retain (fun x _ upper=>old x (upper.trans_le lim)),lim.trans pulled⟩
end NLARootBatch.Packed
end
