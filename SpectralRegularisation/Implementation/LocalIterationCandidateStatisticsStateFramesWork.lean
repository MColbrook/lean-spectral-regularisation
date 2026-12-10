module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsDataWork

@[expose] public section

/-! Attributed proof-irrelevant program-counter frames. Proving them
with abstract block labels keeps imported closed code layouts opaque. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsStateFrames
open DeterministicSpectralRegularisation NLALocalIterationCandidateStatisticsProgram
open NLALocalIterationCandidateStatisticsData

theorem row_call_result {n Xt Y alpha beta pair e : ℕ} {before after : MachineState}
    (b next : ℕ) (h : RowResult n Xt Y alpha beta pair e {before with pc:=0} after) :
    RowResult n Xt Y alpha beta pair e before (callResult b next after) := by exact {h with}

theorem row_guard_input {n Xt Y alpha beta pair e : ℕ} {before after : MachineState}
    (h : RowResult n Xt Y alpha beta pair e (guarded before) after) :
    RowResult n Xt Y alpha beta pair e before after := by exact {h with}

end NLALocalIterationCandidateStatisticsStateFrames
end
