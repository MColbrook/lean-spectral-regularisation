module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupBuildStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem build_all_signed_caches {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let lev:=orderedLevel level
    (dim : a.indices 180000=p.n) → (view : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a) →
    (live : a.indices 180013+5*groupCount lev≤a.indices 31) → (directory : ∀ g,StoredRun lev (a.indices 180013) g a.memory) →
    a.indices 181220=0 → a.indices 180012=groupCount lev → a.indices 181239=1 →
    ∃ t f,execute (signBuildAll side) t a=some f ∧ Halted (signBuildAll side) f ∧ t≤cachePricePrefix lev (groupCount lev)+1 ∧
      f.indices 181220=groupCount lev ∧ f.indices 31=signGroupArena (a.indices 31) p.n (groupCount lev) p.n ∧
      (∀ g : Fin (groupCount lev),let base:=signGroupArena (a.indices 31) p.n g.val (runStart lev g)
        OriginalCacheAt f.memory base level side (physicalX p.n ref) (physicalW p.n ref) g ∧ signCacheTop base p.n (groupSize lev g)≤f.indices 31) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀ k,k∈signPersistentPorts → k≠181220 → f.indices k=a.indices k:=by
  intro level lev dim view live directory start count unit
  have init : SignCacheBuildProgress a a level side (physicalX p.n ref) (physicalW p.n ref) 0:=by
    refine ⟨fun _ _ _=>rfl,fun _ _=>rfl,?_,fun _ h=>by omega⟩
    simp [initial_directory_cursor,signGroupArena]
  have body (i : ℕ) (s : MachineState) (lt : i<groupCount lev) (_ : s.pc=0) (rank : s.indices 181220=i)
      (amount : s.indices 180012=groupCount lev) (one : s.indices 181239=1) (cur : SignCacheBuildProgress a s level side (physicalX p.n ref) (physicalW p.n ref) i):=
    advance_sign_cache_round obs flag side a s frozen i dim view live directory lt rank amount one cur
  obtain ⟨t,f,go,stop,index,_,_,out,time⟩:=counted_by_cost (signBuildAll side) 181220 180012 181239
    0 1 ((signPrepareDirectoryGroup side).length+1) (groupCount lev) (cachePricePrefix lev)
    (by decide) (by decide) (guard_at ..) (fun i s=>SignCacheBuildProgress a s level side (physicalX p.n ref) (physicalW p.n ref) i)
    body (groupCount lev) 0 a (by omega) pc start count unit init
  have last : directoryCursor lev (groupCount lev)=p.n:=by simp [directoryCursor]
  refine ⟨_,_,go,code_halted _ _ _ _ _ stop,by simpa [cachePricePrefix] using time,index,?_,?_,out.prefixWords,out.control⟩
  · have bound : f.indices 31=signGroupArena (a.indices 31) p.n (groupCount lev) (directoryCursor lev (groupCount lev)):=out.frontier
    rw [last] at bound;exact bound
  · exact fun g=>out.cache g g.isLt
end NLARootBatch.Packed
end
