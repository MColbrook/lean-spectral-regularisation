module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallConditionalWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallClockWork

@[expose] public section

/-! Fixed literal-input first selection followed by an actual flag1-only
individual direction call. Every source certificate is produced internally.
The original full selection history remains at its own physical snapshot;
new direction scratch/fresh-memory writes retain the current mathematical
reference and all exact selector/dispatch meanings. No update/Main claim. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARootCubicMainLogRate
open scoped Matrix.Norms.L2Operator

theorem joined_program_halted (seedProgram : Program) (s : MachineState) (hp : s.pc=joinedSize seedProgram) :
    Halted (joinedProgram seedProgram) s := by
  have h:=instruction_at_prefix (chainCode (joinedSources seedProgram) 0 (joinedSize seedProgram)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,joinedProgram,joinedSize,hp] using h

theorem exists_verified_literal_first_individual_call :
    ∃ (seedProgram code : Program) (K : ℝ),code=joinedProgram seedProgram ∧ 0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0<delta → delta<1/2 → ‖A‖ ≤ 1 →
        ∃ (selectionTicks normalizedTicks directionTicks : ℕ) (selected final : MachineState)
            (p : NLARootLocalStagePotential.Parameters),
          execute (NLARootLiteralFirstSelection.program seedProgram) selectionTicks
            (initialState n A delta)=some selected ∧
          Halted (NLARootLiteralFirstSelection.program seedProgram) selected ∧
          NLARootLiteralFirstSelection.Result n A delta seedProgram p selected ∧
          NLARootLiteralFirstSelection.History n A delta seedProgram selected normalizedTicks selectionTicks ∧
          selectionTicks ≤ normalizedTicks+NLARootLiteralFirstSelection.extraClock n p.L ∧
          execute code (selectionTicks+1+(directionTicks+1+0)) (initialState n A delta)=some final ∧
          Halted code final ∧ Result n A delta seedProgram p selected final directionTicks ∧
          directionTicks ≤ 20000*(n+1)^2+10 ∧
          ((selectionTicks+1+(directionTicks+1+0):ℕ):ℝ) ≤
            K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨seedProgram,firstCode,K,hCode,hK,hFirst⟩:=NLARootLiteralFirstSelection.exists_verified_literal_first_selection
  refine ⟨seedProgram,joinedProgram seedProgram,K+mainLogCoefficient 21042 12,rfl,?_,?_⟩
  · have hPos:=main_log_coefficient_positive 21042 12 (by norm_num)
    linarith
  intro n A delta hn hd hu hA
  obtain ⟨a,tn,selected,p,heS,hhS,hSelection,hHistory,hSelectionClock,hRate⟩:=hFirst n A delta hn hd hu hA
  rw [hCode] at heS hhS
  obtain ⟨d,done,heD,hhD,hDClock,hDirection⟩:=conditional_program_correct n A delta seedProgram p selected hSelection
  have hTrace : ChainExecution (joinedSources seedProgram) (initialState n A delta) (a+1+(d+1+0)) done :=
    .cons _ _ _ selected done a (d+1+0) heS hhS (.cons _ [] selected done done d 0 heD hhD (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes (joinedSources seedProgram) (joinedSize seedProgram)
    (by simp [joinedSources]) (initialState n A delta) done (a+1+(d+1+0)) rfl hTrace
  let final : MachineState:={done with pc:=joinedSize seedProgram}
  refine ⟨a,tn,d,selected,final,p,heS,hhS,hSelection,hHistory,hSelectionClock,
    he,joined_program_halted seedProgram final rfl,hDirection.pc_transfer (joinedSize seedProgram),hDClock,?_⟩
  exact combined_clock K n a d delta hn hd (by linarith only [hu]) hRate hDClock

end NLARootFirstIndividualCall
end

