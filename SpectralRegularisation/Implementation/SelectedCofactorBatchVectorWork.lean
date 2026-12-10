module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchResultTransportWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchTransitionsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchVector
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMetadata NLASelectedCofactorBatchTransitions
open NLASelectedCofactorBatchControl

structure Output (column : Bool) (k count table output node ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (batchProgram column) ticks initial=some final
  pc : final.pc=address column 5
  ready : Ready k count table output node final
  result : NLAAdjugateVectorContract.Result k (matrixBase k table node)
    (workBase count k output) initial final
  clock : ticks≤ 2000*(k+1)^5+5

theorem vector_execute (column : Bool) (k count table output node : ℕ)
    (s : MachineState) (hp : s.pc=address column 3)
    (h : Ready k count table output node s) (hNode : node<count)
    (hSep : table+2*count*k*k≤ output) :
    ∃ticks final,Output column k count table output node ticks s final := by
  let args:=prepared column 3 4 vectorAssignments s
  have hSetup : execute (batchProgram column) 4 s=some args :=
    setup_execution column 3 4 vectorAssignments (by decide) rfl s hp
  have hArgs:=vector_arguments column k count table output node s h
  let start : MachineState:={args with pc:=0}
  have hSource : matrixBase k table node+2*k*k≤ workBase count k output :=
    (matrix_before_output count k table output node hSep hNode).trans
      (workBase_ge count k output)
  obtain ⟨tv,result,he,hh,ht,hv⟩:=NLAAdjugateVectorExecution.vectorProgram_correct
    k (matrixBase k table node) (workBase count k output) start rfl
      hArgs.1 hArgs.2.1 hArgs.2.2 hSource
  let final:=callResult column 4 5 result
  have hCall : execute (batchProgram column) (tv+1) args=some final :=
    execute_call column 4 5 NLAAdjugateVectorProgram.vectorProgram (by decide) rfl
      args result (prepared_pc column 3 4 vectorAssignments s) tv he hh
  have hMem : start.memory=s.memory := prepared_memory column 3 4 vectorAssignments s
  have hReal : start.registers=s.registers := prepared_reals column 3 4 vectorAssignments s
  have hIndices : ∀i,55100 ≤ i → start.indices i=s.indices i := by
    intro i hi
    change (prepared column 3 4 vectorAssignments s).indices i=s.indices i
    apply prepared_high
    intro a ha heq
    have hd : ∀a∈vectorAssignments,destination a<55100 := by
      simp [vectorAssignments,NLANaturalIndexCode.destination]
    have hda:=hd a ha
    omega
  have hResult : NLAAdjugateVectorContract.Result k (matrixBase k table node)
      (workBase count k output) s final :=
    NLASelectedCofactorBatchResultTransport.transport k (matrixBase k table node)
      (workBase count k output) s start result final hv hMem hIndices hReal
      (callResult_memory column 4 5 result) (callResult_indices column 4 5 result)
      (callResult_reals column 4 5 result)
  have hReady : Ready k count table output node final := by
    apply ready_high_transfer k count table output node s final h
    intro i hi
    exact hResult.indexFrame i (by omega)
  refine ⟨tv+5,final,?_,rfl,hReady,hResult,?_⟩
  · rw [show tv+5=4+(tv+1) by omega,execute_add,hSetup,Option.bind_some]
    exact hCall
  · omega

end NLASelectedCofactorBatchVector
