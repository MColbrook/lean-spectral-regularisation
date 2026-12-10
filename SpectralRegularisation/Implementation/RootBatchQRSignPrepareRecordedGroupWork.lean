module

public import SpectralRegularisation.Implementation.RootBatchQRSignObservedCacheGroupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignStoredRunHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def OriginalCacheAt {n : ℕ} (mem : ℕ→ℝ) (base : ℕ) (level : Fin n→ℕ) (side : Bool) (X W : CMatrix n) (g : Fin (groupCount (orderedLevel level))) : Prop:=
  let lev:=orderedLevel level
  ∃ z : ℕ→ℕ→ℂ, SignCacheData mem base n (groupSize lev g) (2^groupLevel lev g) side z ∧
    ∀ i : Fin (groupSize lev g),∀ j : Fin n,
      let lab:=sortedPermutation level (NLARootBatch.OccupiedGroups.column lev g i)
      z i.val j.val=(if side then X j lab else W lab j)
theorem OriginalCacheAt.retain {n base : ℕ} {mem mem' : ℕ→ℝ} {level : Fin n→ℕ} {side : Bool} {X W : CMatrix n}
    {g : Fin (groupCount (orderedLevel level))} (h : OriginalCacheAt mem base level side X W g)
    (words : ∀ x,base≤x → x<signCacheTop base n (groupSize (orderedLevel level) g) → mem' x=mem x) :
    OriginalCacheAt mem' base level side X W g:=by
  obtain ⟨z,cache,entries⟩:=h;exact ⟨z,cache.retain words,entries⟩

def signPrepareDirectoryGroup (side : Bool):=sequenceProgram signLoadRun (signBuildCache side)

theorem prepare_stored_reference_group {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev), SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 181220=g.val → a.indices 180000=p.n → StoredRun lev (a.indices 180013) g a.memory →
    ∃ t f,execute (signPrepareDirectoryGroup side) t a=some f ∧ Halted (signPrepareDirectoryGroup side) f ∧
      t≤signLoadPrice lev g+1+signBuildCachePrice p.n (groupSize lev g) (2^groupLevel lev g) ∧
      OriginalCacheAt f.memory (a.indices 31) level side (physicalX p.n ref) (physicalW p.n ref) g ∧
      f.indices 31=signCacheTop (a.indices 31) p.n (groupSize lev g) ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro level lev g view rank dim record
  obtain ⟨u,h,go,hg,ct,hn,m,start,bits,sorted,_,mem,front,ports⟩:=sign_run_from_directory lev g a pc rank dim record
  let c:={h with pc:=0}
  have cm : c.memory=a.memory:=mem
  have fc : c.indices 31=a.indices 31:=front
  have view' : SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen c:=
    view.transport (by rw [fc];exact view.live) (fun x _=>congrFun cm x) (by intro k hk;apply ports;simp at hk ⊢;omega)
  have table : c.indices 179012=c.indices 114352:=sorted.trans (ports _ (by decide)).symm
  obtain ⟨v,f,ex,hh,vt,data,last,old⟩:=observed_cache_group obs flag side c rfl frozen g view' hn m start bits table
  change v≤signBuildCachePrice p.n (groupSize lev g) (2^groupLevel lev g) at vt
  rw [fc] at data last old
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,?_,last,?_⟩
  · refine ⟨_,data,?_⟩
    intro i j lab
    have w : signOriginalLabel level (runStart lev g) i.val=lab.val:=by
      have range : runStart lev g+i.val<p.n:=(NLARootBatch.OccupiedGroups.column lev g i).isLt
      simp only [signOriginalLabel,dif_pos range];rfl
    change signOriginalEntry c side p.n (signOriginalLabel level (runStart lev g) i.val) j.val=_
    rw [w,sign_original_entry_identify,view'.physical_right,view'.physical_left]
  · intro x hx;exact (old x hx).trans (congrFun mem x)
end NLARootBatch.Packed
end
