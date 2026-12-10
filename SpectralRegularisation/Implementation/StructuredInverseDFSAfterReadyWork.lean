module

public import SpectralRegularisation.Implementation.StructuredInverseDFSCallArgumentsWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSBasicCallsWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSRetainedWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSAfterReady
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseSchurModel NLAStructuredInverseDFSRetained
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSFirstDescent NLAStructuredInverseDFSCallArguments

def afterReadySources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program afterArguments,NLAStructuredInverseAfterChildProgram.afterChildProgram scheme,program (stageArguments 0)]

def afterReadyClock (q R N n w base : ℕ) : ℕ :=
  NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData N n w base)+19

/-- All after-child algebra laws are derived from current stored equations and
the two actual inverse identities. Metadata setup and the final stage reset
are executed and charged. The full subtree induction is a separate obligation. -/
theorem after_ready_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base cursor depth : ℕ) (hSize : N=n+n) (hn : 1 ≤ n) (s : MachineState)
    (h : Controls N n w base 2 cursor depth s) (hCache : CacheValues N n w base s)
    (hRetained : Retained (firstData N n w base) s.memory) (M : CMatrix n)
    (hKM : readRect s.memory (principal N n w base) n n*M=1)
    (hMK : M*readRect s.memory (principal N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hTS : readRect s.memory (secondInverse N n w base) n n*
      readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n=1)
    (hST : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
      readRect s.memory (secondInverse N n w base) n n=1)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (leftValues (firstData N n w base) s.memory))
    (A : CMatrix (n+n)) (hA : NLAPositiveGramSchur.splitMatrix n n A=fromBlocks M
      (readRect s.memory (upper N n w base) n n) (readRect s.memory (lower N n w base) n n)
      (readRect s.memory (lowerRight N n w base) n n)) :
    ∃ ticks final, ChainExecution (afterReadySources scheme) s ticks final ∧ ticks ≤ afterReadyClock q R N n w base ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory base (n+n)*A=1 ∧
      A*NLAMatrixMemoryRefinement.readMatrix final.memory base (n+n)=1 ∧
      EntryInputs N w base cursor depth final ∧
      (∀ x, (x < base ∨ base+2*(n+n)*(n+n) ≤ x) →
        (x < NLAStructuredInverseDFSLayout.childBase N n w base ∨
          NLAStructuredInverseAfterChildTrace.workspaceEnd q R (afterData N n w base) ≤ x) →
        final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let ready := run afterArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct afterArguments {s with pc:=0} rfl
  have hmArgs : ready.memory=s.memory := run_memory _ _
  have hrArgs : ready.registers=s.registers := run_reals _ _
  have hiArgs := arguments_high_frame afterArguments s (by simp [afterArguments,NLANaturalIndexCode.destination])
  have hInputs := after_arguments_inputs N n w base s h.toCoreInputs hCache
  have hInputsPC : NLAStructuredInverseAfterChildProgram.Inputs (afterData N n w base) {ready with pc:=0} :=
    NLAStructuredInverseAfterChildSetup.Inputs.transfer (afterData N n w base) hInputs (by intros;rfl)
  have hRetReady : Retained (firstData N n w base) ready.memory := by rw [hmArgs];exact hRetained
  obtain ⟨ticks,inverted,he,hh,hpc,ht,hLeft,hRight,hm,hi,hr⟩ :=
    NLAStructuredInverseAfterChildClient.afterChildProgram_inverse_from_first_phase scheme hq (firstData N n w base) hn
      (secondInverse N n w base) (NLAStructuredInverseDFSLayout.childBase N n w base) base ready.memory {ready with pc:=0} rfl
      hInputsPC (afterData_layout N n w base hSize) (firstData_layout N n w base hSize) M
      (by rw [hmArgs];exact hKM) (by rw [hmArgs];exact hMK) (by rw [hmArgs];exact hDisp)
      (Retained.live_values (firstData N n w base) {ready with pc:=0} hRetReady)
      hRetReady.p_eq hRetReady.q_eq hRetReady.s_eq (by rw [hmArgs];exact hTS) (by rw [hmArgs];exact hST)
      (by rw [hmArgs];exact hApart) (by rw [hmArgs];exact hInjective) A (by rw [hmArgs];exact hA)
  change ticks ≤ NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData N n w base) at ht
  have hReadyControls := Controls.transfer N n w base 2 cursor depth h hiArgs
  have hInverted := Controls.transfer N n w base 2 cursor depth hReadyControls (by intro i hlo;exact hi i (by omega))
  let final := run (stageArguments 0) {inverted with pc:=0}
  obtain ⟨heStage,hhStage,hpStage⟩ := program_correct (stageArguments 0) {inverted with pc:=0} rfl
  have hFinal := stage_controls N n w base 2 0 cursor depth inverted hInverted
  have hTail := ChainExecution.cons (program (stageArguments 0)) [] inverted final final 1 0 heStage hhStage (ChainExecution.nil final)
  have hMiddle := ChainExecution.cons (NLAStructuredInverseAfterChildProgram.afterChildProgram scheme) _ ready inverted final ticks _ he hh hTail
  have hAll := ChainExecution.cons (program afterArguments) _ s ready final 15 _ heArgs hhArgs hMiddle
  have hmStage : final.memory=inverted.memory := run_memory _ _
  refine ⟨15+1+(ticks+1+(1+1+0)),final,hAll,by unfold afterReadyClock;omega,?_,?_,?_,?_,?_,?_⟩
  · rw [hmStage];exact hLeft
  · rw [hmStage];exact hRight
  · exact ⟨hFinal.dimension,hFinal.width,hFinal.base_eq,hFinal.cursor_eq,hFinal.depth_eq,hFinal.stage_eq,hFinal.zero,hFinal.one,hFinal.two⟩
  · intro x hOut hWork
    exact (congrFun hmStage x).trans ((hm x hOut hWork).trans (congrFun hmArgs x))
  · intro i hlo
    apply (run_index_outside (stageArguments 0) {inverted with pc:=0} i ?_).trans
    exact (hi i (by omega)).trans (hiArgs i (by omega))
    simp [stageArguments,NLANaturalIndexCode.destination]
    omega
  · intro i hlo
    exact (congrFun (run_reals (stageArguments 0) _) i).trans ((hr i hlo).trans (congrFun hrArgs i))

end NLAStructuredInverseDFSAfterReady

