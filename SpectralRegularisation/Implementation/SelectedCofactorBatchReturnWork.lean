module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchInvariantWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchTransitionsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchReturn
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMetadata NLASelectedCofactorBatchTransitions
open NLASelectedCofactorBatchControl NLASelectedCofactorBatchInvariant

structure Returned (k count output : ℕ) (s : MachineState) : Prop where
  rows : s.indices 0=count
  columns : s.indices 1=k
  outputPointer : s.indices 15=output
  rowEnd : s.indices 16=workBase count k output
  workspaceEnd : s.indices 17=finalEnd count k output
  fullEnd : s.indices 18=finalEnd count k output
  scratchStart : s.indices 19=workBase count k output

theorem return_execute (column : Bool) (k count table output : ℕ)
    (original s : MachineState) (hp : s.pc=address column 2)
    (h : Invariant column k count table output count original s) :
    ∃final,execute (batchProgram column) 9 s=some final ∧
      final.pc=address column 9 ∧ Invariant column k count table output count original final ∧
      Returned k count output final := by
  let entered : MachineState:={s with pc:=address column 8}
  have hg : execute (batchProgram column) 1 s=some entered := by
    simpa only [h.ready.node_eq,h.ready.count_eq,lt_self_iff_false,if_false] using
      (guard column s hp)
  have hEntered : Invariant column k count table output count original entered :=
    at_pc column k count table output count (address column 8) original s h
  let final:=prepared column 8 9 returnAssignments entered
  have he : execute (batchProgram column) 8 entered=some final :=
    setup_execution column 8 9 returnAssignments (by decide) rfl entered rfl
  have hReady : Ready k count table output count final := by
    apply ready_high_transfer k count table output count entered final hEntered.ready
    intro i hi
    apply prepared_high
    intro a ha heq
    have hd : ∀a∈returnAssignments,NLANaturalIndexCode.destination a<56000 := by
      simp [returnAssignments,NLANaturalIndexCode.destination]
    have hda:=hd a ha
    omega
  have hInv : Invariant column k count table output count original final := by
    apply transfer column k count table output count original entered final hEntered hReady
    · exact prepared_memory column 8 9 returnAssignments entered
    · intro i hi
      apply prepared_high
      intro a ha heq
      have hd : ∀a∈returnAssignments,NLANaturalIndexCode.destination a<56100 := by
        simp [returnAssignments,NLANaturalIndexCode.destination]
      have hda:=hd a ha
      omega
    · intro i hi
      exact congrFun (prepared_reals column 8 9 returnAssignments entered) i
  have hArgs:=return_arguments column k count table output entered hEntered.ready.toCached
  refine ⟨final,?_,prepared_pc column 8 9 returnAssignments entered,hInv,?_⟩
  · rw [show 9=1+8 by omega,execute_add,hg,Option.bind_some]
    exact he
  · exact ⟨hArgs.1,hArgs.2.1,hArgs.2.2.1,hArgs.2.2.2.1,
      hArgs.2.2.2.2.1,hArgs.2.2.2.2.2.1,hArgs.2.2.2.2.2.2⟩

end NLASelectedCofactorBatchReturn
