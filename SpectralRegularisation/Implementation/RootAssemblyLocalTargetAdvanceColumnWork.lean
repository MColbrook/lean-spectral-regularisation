module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSlotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def bumpLocal(counter:ℕ):List Assignment:=[.literal 193156 1,.add counter counter 193156]
theorem bump_local {a:MachineState} (counter:ℕ)(diff:counter≠193156):
    (run (bumpLocal counter) a).indices counter=a.indices counter+1 ∧
      ∀ i,i≠counter → i≠193156 → (run (bumpLocal counter) a).indices i=a.indices i:=by
  constructor
  · simp [bumpLocal,run,applyAssignment,destination,value,Function.update_apply,diff]
  · intro i h g;simp [bumpLocal,run,applyAssignment,destination,value,Function.update_apply,h,g]
def writeNextCol(side:Bool):=sequenceProgram (localSlot side) (program (bumpLocal 193153))
theorem write_next_col(side:Bool)(a:MachineState)(pc:a.pc=0):
    ∃ t f,execute (writeNextCol side) t a=some f ∧ Halted (writeNextCol side) f ∧ t≤35 ∧
      NLAPolynomialDegree.readComplex f.memory (entryDestination a) 0=sourceEntry side a ∧
      (∀ z,z≠entryDestination a → z≠entryDestination a+1 → f.memory z=a.memory z) ∧
      f.indices 193153=a.indices 193153+1 ∧
      (∀ i,slotIKept i → i≠193153 → f.indices i=a.indices i) ∧ ∀ i,i∉[191630,191631,191632] → f.registers i=a.registers i:=by
  obtain ⟨t,b,ex,hb,bill,val,mem,idx,reg⟩:=local_slot side a pc
  let c:MachineState:={b with pc:=0}
  let g:=run (bumpLocal 193153) c
  have move:=program_correct (bumpLocal 193153) c rfl
  obtain ⟨inc,other⟩:=bump_local (a:=c) 193153 (by decide)
  have gm:g.memory=b.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb move.1,halted_sequence _ _ _ move.2.1,?_,?_,?_,?_,?_,?_⟩
  · change t+1+2≤35;omega
  · change NLAPolynomialDegree.readComplex g.memory _ 0=_;rw [gm];exact val
  · intro z h1 h2;exact (congrFun gm z).trans (mem z h1 h2)
  · change g.indices 193153=_
    exact inc.trans (congrArg (·+1) (idx _ (by decide)))
  · intro i keep outside
    exact (other i outside (fun same=>by subst i;exact (show ¬slotIKept 193156 by decide) keep)).trans (idx i keep)
  · intro i safe;exact (congrFun (run_reals (bumpLocal 193153) c) i).trans (reg i safe)
end NLARootBatch.LocalTarget
end
