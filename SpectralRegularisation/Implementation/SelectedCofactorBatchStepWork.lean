module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchCompletionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchStep
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMetadata NLASelectedCofactorBatchTransitions
open NLASelectedCofactorBatchControl NLASelectedCofactorBatchInvariant
open NLASelectedCofactorBatchCompletion

theorem step_execute (column : Bool) (k count table output node : ℕ)
    (original s : MachineState) (hp : s.pc=address column 2)
    (h : Invariant column k count table output node original s)
    (hNode : node<count) (hSep : table+2*count*k*k≤ output) :
    ∃ticks final,execute (batchProgram column) ticks s=some final ∧
      final.pc=address column 2 ∧
      Invariant column k count table output (node+1) original final ∧ ticks≤ roundClock k := by
  let entered : MachineState:={s with pc:=address column 3}
  have hGuard : execute (batchProgram column) 1 s=some entered := by
    have hg:=guard column s hp
    simpa only [h.ready.node_eq,h.ready.count_eq,if_pos hNode] using hg
  have hEntered : Invariant column k count table output node original entered :=
    at_pc column k count table output node (address column 3) original s h
  obtain ⟨tv,v,hv⟩:=NLASelectedCofactorBatchVector.vector_execute column
    k count table output node entered rfl hEntered.ready hNode hSep
  obtain ⟨tc,c,hc⟩:=NLASelectedCofactorBatchCopy.copy_execute column
    k count table output node v hv.pc hv.ready hNode hv.result.rightPointer hv.result.leftPointer
  let final:=prepared column 7 2 advanceAssignments c
  have hAdvance : execute (batchProgram column) 4 c=some final :=
    setup_execution column 7 2 advanceAssignments (by decide) rfl c hc.pc
  have hMem : final.memory=c.memory := prepared_memory column 7 2 advanceAssignments c
  have hInvariant : Invariant column k count table output (node+1) original final := by
    refine ⟨advance_ready column k count table output node c hc.ready,?_,?_,?_,?_⟩
    · intro oldNode hOld
      by_cases hold : oldNode<node
      · have hCert:=previous_certified column k count table output node oldNode tv tc
          original entered v c hv hc hNode hold (hEntered.completed oldNode hold)
        simpa only [hMem] using hCert
      · have he : oldNode=node := by omega
        subst oldNode
        have hCert:=current_certified column k count table output node tv tc
          original entered v c hv hc hNode hSep
          (fun x hx=>hEntered.memory x (Or.inl hx))
        simpa only [hMem] using hCert
    · intro x hx
      exact (congrFun hMem x).trans
        ((memory_after_calls column k count table output node tv tc entered v c hv hc hNode x hx).trans
          (hEntered.memory x hx))
    · intro i hi
      have ha : final.indices i=c.indices i := by
        apply prepared_high
        intro a hh heq
        have hd : ∀a∈advanceAssignments,NLANaturalIndexCode.destination a<56100 := by
          simp [advanceAssignments,NLANaturalIndexCode.destination]
        have hda:=hd a hh
        omega
      exact ha.trans ((hc.indices i hi).trans
        ((hv.result.indexFrame i (by omega)).trans (hEntered.indices i hi)))
    · intro i hi
      have ha : final.registers i=c.registers i :=
        congrFun (prepared_reals column 7 2 advanceAssignments c) i
      exact ha.trans ((hc.reals i hi).trans
        ((hv.result.realFrame i hi).trans (hEntered.reals i hi)))
  refine ⟨1+(tv+(tc+4)),final,?_,prepared_pc column 7 2 advanceAssignments c,hInvariant,?_⟩
  · rw [execute_add,hGuard,Option.bind_some,execute_add,hv.execution,Option.bind_some,
      execute_add,hc.execution,Option.bind_some]
    exact hAdvance
  · have ht:=hv.clock
    have hcBound:=hc.clock
    unfold roundClock
    omega

end NLASelectedCofactorBatchStep
