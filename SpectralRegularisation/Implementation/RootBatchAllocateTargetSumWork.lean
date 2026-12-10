module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.RootBatchSelectOccupiedGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def allocateSumArgs : List Assignment:=[.literal 132698 0,.add 133012 0 132698,.add 132797 31 132698,
  .literal 132699 2,.mul 0 133012 132699,.add 16 132797 132698,.add 31 132797 0,
  .add 133011 31 132698,.literal 133000 0,.literal 133003 1]
def allocateTargetSum :=sequenceProgram (program allocateSumArgs) NLAZeroWordArray.zeroProgram

/-- Reuse the nine-instruction zero-array kernel. The accumulator starts
at the previous frontier and the temporary group arena starts immediately
after its two words per coordinate. -/
theorem allocate_zero_target_sum (a : MachineState) (pc : a.pc=0) :
    ∃ t f,execute allocateTargetSum t a=some f ∧ Halted allocateTargetSum f ∧ t≤8*a.indices 0+16 ∧
      f.indices 132797=a.indices 31 ∧ f.indices 133012=a.indices 0 ∧
      f.indices 31=a.indices 31+2*a.indices 0 ∧ f.indices 133011=f.indices 31 ∧
      f.indices 133000=0 ∧ f.indices 133003=1 ∧
      (∀ i<a.indices 0,complexWord f.memory (f.indices 132797+2*i)=0) ∧
      (∀ j,j<a.indices 31 ∨ a.indices 31+2*a.indices 0≤j → f.memory j=a.memory j) ∧
      (∀ k,132700≤k → k≠132797 → k≠133012 → k≠133011 → k≠133000 → k≠133003 → f.indices k=a.indices k) ∧
      (∀ k,1≤k → f.registers k=a.registers k) ∧ ∀ side,f.indices (selectedPanel side)=a.indices (selectedPanel side) :=by
  obtain ⟨go,hp,_⟩:=NLANaturalIndexCode.program_correct allocateSumArgs a pc
  let c:={run allocateSumArgs a with pc:=0}
  have cfg : c.indices 0=2*a.indices 0 ∧ c.indices 16=a.indices 31 ∧ c.indices 132797=a.indices 31 ∧
      c.indices 133012=a.indices 0 ∧ c.indices 31=a.indices 31+2*a.indices 0 ∧ c.indices 133011=c.indices 31 ∧
      c.indices 133000=0 ∧ c.indices 133003=1:=by
    simp [c,allocateSumArgs,run,applyAssignment,destination,value,Nat.mul_comm]
  obtain ⟨cnt,dst,acc,dim,top,scratch,idx,one⟩:=cfg
  obtain ⟨t,f,ex,hh,_,zero,old,_,ix,reg,time⟩:=NLAZeroWordArray.zeroProgram_correct (2*a.indices 0) (a.indices 31) c rfl cnt dst
  have start : f.indices 132797=a.indices 31:=(ix _ (by decide)).trans acc
  have mem : c.memory=a.memory:=run_memory _ _
  have preserve (k : ℕ) (hi : 4≤k) (h16 : k≠16) (h31 : k≠31) (ha : k≠132698) (hb : k≠132699)
      (hd : k≠132797) (hn : k≠133012) (hf : k≠133011) (hj : k≠133000) (ho : k≠133003) :
      f.indices k=a.indices k:=by
    rw [ix k hi];have n0 : k≠0:=by omega
    simp [c,allocateSumArgs,run,applyAssignment,destination,value,Function.update_of_ne h16,Function.update_of_ne h31,
      Function.update_of_ne ha,Function.update_of_ne hb,Function.update_of_ne hd,Function.update_of_ne hn,
      Function.update_of_ne hf,Function.update_of_ne hj,Function.update_of_ne ho,Function.update_of_ne n0]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hp ex,halted_sequence _ _ _ hh,by change 10+1+t≤_;omega,
    start,(ix _ (by decide)).trans dim,(ix _ (by decide)).trans top,(ix _ (by decide)).trans (scratch.trans (ix _ (by decide)).symm),
    (ix _ (by decide)).trans idx,(ix _ (by decide)).trans one,?_,?_,?_,?_,?_⟩
  · intro i hi;change complexWord f.memory (f.indices 132797+2*i)=0;rw [start]
    apply Complex.ext
    · exact zero (2*i) (by omega)
    · change f.memory (a.indices 31+2*i+1)=0;rw [Nat.add_assoc];exact zero (2*i+1) (by omega)
  · intro x outside;exact (old x outside).trans (congrFun mem x)
  · intro k hk hd hn hf hj ho;apply preserve k <;> omega
  · intro k hk;exact (reg k hk).trans (congrFun (run_reals allocateSumArgs a) k)
  · intro side;apply preserve <;> cases side <;> decide
end NLARootBatch.Packed
end
