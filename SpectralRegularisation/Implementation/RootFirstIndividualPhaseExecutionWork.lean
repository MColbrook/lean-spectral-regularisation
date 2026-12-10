module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseOutputWork

@[expose] public section

/-! Actual fixed five-stage charged execution. The discriminant and
weighted selector are run; their successful trace is never supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend

theorem actual_execution (backend : UniformBackend)
    (n : ℕ) (A0 : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions pencilInput initial : MachineState) (directionTicks : ℕ)
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks) :
    ∃ (ticks kernelTicks F Ab A j : ℕ) (kernel : MachineState) (z : ℂ),
      execute (program backend) ticks {initial with pc:=0}=some {returned kernel with pc:=size backend} ∧
      Halted (program backend) {returned kernel with pc:=size backend} ∧
      (ticks:ℝ) ≤ clock backend n Ab A ∧
      Kernel backend n (NLARootFirstIndividualPencil.P n pencilInput)
        (NLARootFirstIndividualPencil.Q n pencilInput) p.radius initial kernel kernelTicks F Ab A j z := by
  obtain ⟨tk,F,Ab,A,j,kernel,z,hk⟩:=actual_kernel backend n A0 delta seedProgram p
    selected directions pencilInput initial directionTicks h
  have hSetup:=NLANaturalIndexCode.program_correct initialAssignments {initial with pc:=0} rfl
  have hReal:=prepare_real_correct {prepared initial with pc:=0} rfl
  have hFinish:=NLANaturalIndexCode.program_correct finishAssignments {kernel with pc:=0} rfl
  have hPub:=finish_real_correct {finished kernel with pc:=0} rfl
  let ticks:=40+1+(3+1+(tk+1+(27+1+(4+1+0))))
  have trace : ChainExecution (sources backend) {initial with pc:=0} ticks (returned kernel) :=
    .cons _ _ {initial with pc:=0} (prepared initial) (returned kernel) 40 _ hSetup.1 hSetup.2.1
      (.cons _ _ (prepared initial) (ready initial) (returned kernel) 3 _ hReal.1 hReal.2
        (.cons _ _ (ready initial) kernel (returned kernel) tk _ hk.execution hk.halted
          (.cons _ _ kernel (finished kernel) (returned kernel) 27 _ hFinish.1 hFinish.2.1
            (.cons _ [] (finished kernel) (returned kernel) (returned kernel) 4 0
              hPub.1 hPub.2 (.nil (returned kernel))))))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources backend) (size backend)
    (by simp [sources]) {initial with pc:=0} (returned kernel) ticks rfl trace
  refine ⟨ticks,tk,F,Ab,A,j,kernel,z,he,program_halted backend _ rfl,?_,hk⟩
  dsimp only [ticks]
  rw [wrapper_ticks,Nat.cast_add,Nat.cast_ofNat]
  dsimp only [clock]
  linarith only [hk.clock]

end NLARootFirstIndividualPhase
end
