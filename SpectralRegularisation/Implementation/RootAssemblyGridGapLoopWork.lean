module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapCompareWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapDifferenceWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapMinimumWork
public import SpectralRegularisation.Implementation.RootAssemblyCountedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def oldAt (s : MachineState) (k : ℕ) := readComplex s.memory (s.indices 95) k
def held (s : MachineState) : ℂ := ⟨s.registers 8,s.registers 9⟩

def gapBody := sequenceProgram difference comparePair

structure GapInv (s f : MachineState) (k : ℕ) : Prop where
  ctr : f.indices 93=k
  ptr : f.indices 91=s.indices 95+2*k
  idx : ∀ j,j≠91 → j≠93 → f.indices j=s.indices j
  reals : ∀ j,7≤j → f.registers j=s.registers j
  mem : f.memory=s.memory
  best : Best (held s) (oldAt s) k (f.registers 0) (f.registers 1)

theorem gap_round {s f : MachineState} {k : ℕ} (h : GapInv s f k) (one : s.indices 92=1) :
    ∃ t g,execute gapBody t {f with pc:=0}=some g ∧ Halted gapBody g ∧ t≤20 ∧ GapInv s g (k+1) := by
  let d:=differences f
  obtain ⟨ed,hd⟩:=differences_run f ((h.idx 92 (by decide) (by decide)).trans one)
  obtain ⟨u,g,ex,hg,ct,result⟩:=compare_run d
  have both:=execute_sequence difference comparePair {f with pc:=0} d g 7 u ed hd ex
  have score : sq d=distanceScore (held s) (oldAt s k):=by
    simp [sq,d,differences,held,oldAt,readComplex,distanceScore,h.ptr,h.mem,h.reals 8 (by decide),h.reals 9 (by decide)]
  have lval : sumAbs d=l1 (held s-oldAt s k):=by
    simp [sumAbs,d,differences,held,oldAt,readComplex,l1,h.ptr,h.mem,h.reals 8 (by decide),h.reals 9 (by decide)]
  have d0 : d.registers 0=f.registers 0:=by simp [d,differences]
  have d1 : d.registers 1=f.registers 1:=by simp [d,differences]
  refine ⟨_,_,both,halted_sequence _ _ _ hg,by omega,?_,?_,?_,?_,result.mem.trans h.mem,?_⟩
  · change g.indices 93=_;simp [result.idx,d,differences,h.ctr]
  · change g.indices 91=_;simp [result.idx,d,differences,h.ptr,Nat.mul_succ,Nat.add_assoc]
  · intro j a b
    change g.indices j=_
    simp [result.idx,d,differences,a,b,h.idx j a b]
  · intro j hj
    exact (result.frame j hj).trans (by simp [d,differences,show j≠3 by omega,show j≠4 by omega,h.reals j hj])
  · change Best _ _ (k+1) (g.registers 0) (g.registers 1)
    rw [result.best,result.lone]
    simpa only [improve,score,lval,d0,d1] using best_succ h.best

def gapLoop := NLARootAssemblyCountedScan.loopCode 93 94 gapBody

theorem gap_loop (s : MachineState) (ctr : s.indices 93=0) (ptr : s.indices 91=s.indices 95)
    (one : s.indices 92=1) (score : s.registers 0=64) (tax : s.registers 1=0) :
    ∃ t f,execute gapLoop t {s with pc:=0}=some f ∧ Halted gapLoop f ∧ t≤22*s.indices 94+1 ∧
      GapInv s f (s.indices 94) := by
  rw [Nat.mul_comm 22]
  apply NLARootAssemblyCountedScan.bounded 93 94 (s.indices 94) 20 gapBody (fun i f=>GapInv s f i)
    (left:=s.indices 94) (i:=0)
  · intro k f pc h;exact ⟨h.ctr,h.ptr,h.idx,h.reals,h.mem,h.best⟩
  · intro k f h;exact ⟨h.ctr,h.idx 94 (by decide) (by decide)⟩
  · intro k f hk h;exact gap_round h one
  · simp
  · exact ⟨ctr,by simpa using ptr,fun _ _ _=>rfl,fun _ _=>rfl,rfl,by rw [score,tax];exact best_init _ _⟩

end NLARootAssemblyGridRadius
end
