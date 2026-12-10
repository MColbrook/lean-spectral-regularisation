module

public import SpectralRegularisation.Implementation.RootPhaseParametersRuntimeWork

@[expose] public section

/-! Constant-code publication of the full approved phase parameters.
The only raw conditions are pc0 and n>=2; every physical frame is retained. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParameters
open DeterministicSpectralRegularisation NLARootPhaseParametersProgram

theorem phaseProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0) :
    ∃ ticks final,execute phaseProgram ticks initial=some final ∧ Halted phaseProgram final ∧
      ticks ≤ 10000*(initial.indices 0+1) ∧ Result initial final := by
  obtain ⟨ticks,final,hE,hpc,hBound,hCache,hM,hK⟩:=
    NLARootPhaseParametersRuntime.phaseProgram_execution initial hp hn
  exact ⟨ticks,final,hE,root_halted final hpc,hBound,
    NLARootPhaseParametersStages.result_of_values initial final hn hCache hM hK⟩

theorem exists_fixed_phase_parameters :
    ∃ p : Program,∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
      ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
        ticks ≤ 10000*(initial.indices 0+1) ∧ Result initial final := by
  exact ⟨phaseProgram,phaseProgram_correct⟩

end NLARootPhaseParameters
end
