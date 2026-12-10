module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchWordsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchTransitionsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchCopy
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAAdjugateVectorLayout
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMetadata NLASelectedCofactorBatchTransitions
open NLASelectedCofactorBatchControl NLASelectedCofactorBatchWords

structure Output (column : Bool) (k count table output node ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (batchProgram column) ticks initial=some final
  pc : final.pc=address column 7
  ready : Ready k count table output node final
  values : ∀i : Fin k,readComplex final.memory output (node*k+i.val)=
    readComplex initial.memory (selectedBase column k (workBase count k output)) i.val
  memory : ∀x,x<rowBase k output node ∨ rowBase k output node+2*k≤ x →
    final.memory x=initial.memory x
  indices : ∀i,56100 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks≤ 12*k+49

theorem copy_execute (column : Bool) (k count table output node : ℕ)
    (s : MachineState) (hp : s.pc=address column 5)
    (h : Ready k count table output node s) (hNode : node<count)
    (hRight : s.indices 16=rightBase k (workBase count k output))
    (hLeft : s.indices 17=leftBase k (workBase count k output)) :
    ∃ticks final,Output column k count table output node ticks s final := by
  let args:=prepared column 5 6 (copyAssignments column) s
  have hSetup : execute (batchProgram column) 7 s=some args :=
    setup_execution column 5 6 (copyAssignments column) (by decide) rfl s hp
  have hArgs:=copy_arguments column k count table output node s h hRight hLeft
  rcases hArgs with ⟨h0,h1,h2,h3,h15,h16⟩
  let start : MachineState:={args with pc:=0}
  obtain ⟨tc,result,he,hh,hpc,hBound,hCopied,hr0,hr1,hr15,hr16,hm,hi,hr⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct 1 k k k
      (selectedBase column k (workBase count k output)) (rowBase k output node)
      start rfl h0 h1 h2 h3 h15 h16 (le_refl _) (le_refl _)
      (Or.inr (copy_separate column count k output node hNode))
  let final:=callResult column 6 7 result
  have hCall : execute (batchProgram column) (tc+1) args=some final :=
    execute_call column 6 7 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl
      args result (prepared_pc column 5 6 (copyAssignments column) s) tc he hh
  have hMem : start.memory=s.memory :=
    prepared_memory column 5 6 (copyAssignments column) s
  have hReadyArgs : Ready k count table output node args :=
    ready_prepared column k count table output node 5 6 (copyAssignments column) s h
      (Or.inr rfl)
  have hReady : Ready k count table output node final := by
    apply ready_high_transfer k count table output node args final hReadyArgs
    intro i hri
    exact hi i (by omega)
  have hFinalMemory : final.memory=result.memory := callResult_memory column 6 7 result
  have hFinalIndices : final.indices=result.indices := callResult_indices column 6 7 result
  have hFinalReals : final.registers=result.registers := callResult_reals column 6 7 result
  have hPC : final.pc=address column 7 := callResult_pc column 6 7 result
  refine ⟨tc+8,final,?_,hPC,hReady,?_,?_,?_,?_,?_⟩
  · rw [show tc+8=7+(tc+1) by omega,execute_add,hSetup,Option.bind_some]
    exact hCall
  · intro i
    rw [hFinalMemory]
    rw [←read_row result.memory k output node i.val]
    simpa only [hMem] using copied_complex_row k
      (selectedBase column k (workBase count k output)) (rowBase k output node)
      start.memory result.memory hCopied i.val i.isLt
  · intro x hx
    rw [hFinalMemory]
    exact (hm x (by simpa only [Nat.one_mul] using hx)).trans (congrFun hMem x)
  · intro i hri
    rw [hFinalIndices]
    exact (hi i (by omega)).trans
      (setting_high column 5 6 (copyAssignments column) s
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) i hri)
  · intro i hri
    rw [hFinalReals]
    exact (hr i (by omega)).trans
      (congrFun (prepared_reals column 5 6 (copyAssignments column) s) i)
  · omega

end NLASelectedCofactorBatchCopy
