module

public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedGroupDriverCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.GroupDriver
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def groupSetup : List Assignment := [.literal 181220 0,.literal 183048 1]
def groupStart (a : MachineState) : MachineState := {run groupSetup a with pc:=0}
def countedGroups (body : Program) := sequenceProgram (program groupSetup) (groupScan body)
def countedExit (body : Program) (a : MachineState) : MachineState :=
  relocateState (program groupSetup).length {a with pc:=body.length+1}

structure AtGroup (N g : ℕ) (s : MachineState) : Prop where
  pc : s.pc=0
  number : s.indices 181220=g
  count : s.indices 180012=N
  one : s.indices 183048=1

inductive ExecutedGroups (body : Program) : MachineState → List ℕ → MachineState → Prop
  | empty (s : MachineState) : ExecutedGroups body s [] s
  | next {first s f : MachineState} {times : List ℕ} {u : ℕ}
      (prior : ExecutedGroups body first times s) (ex : execute body u s=some f) (done : Halted body f) :
      ExecutedGroups body first (times++[u]) (afterGroup f)

/-- A client supplies the genuine single-group execution. The explicit
post-state is the one produced by the guard's actual increment. -/
def StepContract (body : Program) (N : ℕ) (inv : ℕ→MachineState→Prop) (price : ℕ→ℕ) : Prop :=
  ∀ j, j<N → ∀ s,AtGroup N j s → inv j s → ∃ u f,execute body u s=some f ∧ Halted body f ∧
    f.indices 181220=j ∧ f.indices 180012=N ∧ f.indices 183048=1 ∧ inv (j+1) (afterGroup f) ∧ u≤price j

theorem group_prefix_execution (body : Program) (N : ℕ) (inv : ℕ→MachineState→Prop) (price : ℕ→ℕ)
    (step : StepContract body N inv price) (a : MachineState) (head : AtGroup N 0 a)
    (initial : inv 0 a) (k : ℕ) (cap : k≤N) :
    ∃ (times : List ℕ) (s : MachineState),times.length=k ∧
      execute (groupScan body) (times.sum+2*k) a=some s ∧ ExecutedGroups body a times s ∧ AtGroup N k s ∧
      inv k s ∧ times.sum≤∑ j∈Finset.range k,price j := by
  induction k with
  | zero => exact ⟨[],a,rfl,rfl,.empty a,head,initial,by simp⟩
  | succ k ih =>
    obtain ⟨times,s,len,run,history,now,progress,cost⟩:=ih (by omega)
    obtain ⟨u,f,ex,hf,current,bound,one,more,paid⟩:=step k (by omega) s now progress
    have enter:=group_scan_enter body s now.pc (by rw [now.number,now.count];omega)
    obtain ⟨core,inst⟩:=group_scan_body body s f u now.pc ex hf
    have back:=group_scan_return body _ inst
    have first:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ run enter
    have middle:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ first core
    have last:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ middle back
    have priceEq : (times++[u]).sum+2*(k+1)=times.sum+2*k+1+u+1:=by simp;omega
    have next : AtGroup N (k+1) (afterGroup f) := by
      refine ⟨rfl,?_,(after_group_index_frame _ _ (by decide)).trans bound,
        (after_group_index_frame _ _ (by decide)).trans one⟩
      simp [afterGroup,current,one]
    refine ⟨_,afterGroup f,by simp [len],?_,.next history ex hf,next,more,?_⟩
    · rw [priceEq];exact last
    · simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Finset.sum_range_succ]
      omega

/-- One fixed setup and one checked guard per actual group. The clock
uses the body times in the returned executed trace, including the final guard. -/
theorem execute_counted_groups (body : Program) (N : ℕ) (inv : ℕ→MachineState→Prop) (price : ℕ→ℕ)
    (step : StepContract body N inv price) (a : MachineState) (pc : a.pc=0) (count : a.indices 180012=N)
    (initial : inv 0 (groupStart a)) :
    ∃ (times : List ℕ) (last : MachineState),times.length=N ∧ ExecutedGroups body (groupStart a) times last ∧
      AtGroup N N last ∧ inv N last ∧
      execute (countedGroups body) (times.sum+2*N+4) a=some (countedExit body last) ∧
      Halted (countedGroups body) (countedExit body last) ∧ times.sum≤∑ j∈Finset.range N,price j := by
  obtain ⟨start,halt,_⟩:=program_correct groupSetup a pc
  have first : AtGroup N 0 (groupStart a) := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [groupStart,groupSetup,run,applyAssignment,destination,value,count]
  obtain ⟨times,last,len,ex,path,head,final,cost⟩:=group_prefix_execution body N inv price step _ first initial N le_rfl
  obtain ⟨stop,hh⟩:=group_scan_exit body last head.pc (by rw [head.number,head.count])
  have whole:=execute_sequence (program groupSetup) (groupScan body) _ _ _ _ _ start halt
    (NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ ex stop)
  refine ⟨times,last,len,path,head,final,?_,halted_sequence _ _ _ hh,cost⟩
  change execute (countedGroups body) (2+1+(times.sum+2*N+1)) a=_ at whole
  rw [show 2+1+(times.sum+2*N+1)=times.sum+2*N+4 by omega] at whole
  exact whole
end NLARootBatch.GroupDriver
end
