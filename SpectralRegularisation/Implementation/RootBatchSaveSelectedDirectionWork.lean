module

public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootBatchWholeSelectedTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def directionPanel (left : Bool) : ℕ:=if left then 177001 else 177000
def directionSlot (s : MachineState) (left : Bool) :=s.indices (directionPanel left)+2*(s.indices 143010*s.indices 133012)
def saveDirectionArgs (left : Bool) : List Assignment:=[.literal 132698 0,.literal 132699 2,
  .mul 132697 143010 133012,.mul 132697 132699 132697,.add 16 (directionPanel left) 132697,
  .add 0 133012 132698,.add 15 133016 132698]
def saveDirection (left : Bool) :=sequenceProgram (program (saveDirectionArgs left)) NLAComplexArrayCopy.copyProgram

/-- Copy the normalized vector from the actual final-product base into
its selected ordinal in a preallocated dense direction panel. All other
target rows and the source vector survive the copy. -/
theorem save_selected_direction (a : MachineState) (pc : a.pc=0) (left : Bool)
    (separate : directionSlot a left+2*a.indices 133012≤a.indices 133016) :
    ∃ t f,execute (saveDirection left) t a=some f ∧ Halted (saveDirection left) f ∧ t≤12*a.indices 133012+24 ∧
      (∀ i<a.indices 133012,complexWord f.memory (directionSlot a left+2*i)=complexWord a.memory (a.indices 133016+2*i)) ∧
      (∀ x,x<directionSlot a left ∨ directionSlot a left+2*a.indices 133012≤x → f.memory x=a.memory x) ∧
      (∀ k,133000≤k → f.indices k=a.indices k) ∧ f.indices 31=a.indices 31 :=by
  obtain ⟨go,hp,_⟩:=NLANaturalIndexCode.program_correct (saveDirectionArgs left) a pc
  let c:={run (saveDirectionArgs left) a with pc:=0}
  have cfg : c.indices 0=a.indices 133012 ∧ c.indices 15=a.indices 133016 ∧ c.indices 16=directionSlot a left:=by
    cases left <;> simp [c,saveDirectionArgs,run,applyAssignment,destination,value,directionSlot,directionPanel]
  obtain ⟨t,f,copy,hh,_,cost,_,_,_,words,old,ix,_⟩:=NLAComplexArrayCopy.copyProgram_correct _ _ _ (Or.inl separate)
    c rfl cfg.1 cfg.2.1 cfg.2.2
  have mem : c.memory=a.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hp copy,halted_sequence _ _ _ hh,by change 7+1+t≤_;omega,?_,?_,?_,?_⟩
  · intro i hi;have x:=words i hi;rw [mem] at x;exact x
  · intro x out;exact (old x out).trans (congrFun mem x)
  · intro k hk;change f.indices k=_
    have atc:=ix k (by omega) (by simp;omega)
    rw [atc]
    simp [c,saveDirectionArgs,run,applyAssignment,destination,value,
      Function.update_of_ne (show k≠0 by omega),Function.update_of_ne (show k≠15 by omega),Function.update_of_ne (show k≠16 by omega),
      Function.update_of_ne (show k≠132697 by omega),Function.update_of_ne (show k≠132698 by omega),Function.update_of_ne (show k≠132699 by omega)]
  · change f.indices 31=_;rw [ix 31 (by decide) (by decide)];simp [c,saveDirectionArgs,run,applyAssignment,destination,value]
end NLARootBatch.Packed
end
