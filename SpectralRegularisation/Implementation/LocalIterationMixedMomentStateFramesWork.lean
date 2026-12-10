module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentExecutionDataWork

@[expose] public section

/-! Attributed data-only program-counter transport. The abstract pc
keeps the fixed closed program layout out of record elaboration. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentStateFrames
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentExecutionData

theorem result_output_pc {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with}

end NLALocalIterationMixedMomentStateFrames
end
