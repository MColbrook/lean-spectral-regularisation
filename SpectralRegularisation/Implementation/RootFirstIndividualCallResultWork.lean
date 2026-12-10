module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallFrameWork

@[expose] public section

/-! PC-only compiler returns preserve every physical output conclusion.
The complete original first-selection certificate remains at its source
snapshot, while current reference/selector meanings are retransported. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation

theorem Frame.pc_transfer {n : ℕ} {initial final : MachineState}
    (f : Frame n initial final) (pc : ℕ) : Frame n initial {final with pc:=pc} :=
  ⟨f.dimension,f.bits,f.memory_prefix,f.frontier_growth,f.frontier_bound,f.metadata,f.high_indices,f.reals⟩

theorem Result.to_frame {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState} {ticks : ℕ}
    (h : Result n A delta seedProgram p initial final ticks) : Frame n initial final :=
  ⟨h.dimension,h.bits,h.memory_prefix,h.frontier_growth,h.frontier_bound,h.metadata,h.high_indices,h.reals⟩

theorem Result.pc_transfer {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState} {ticks : ℕ}
    (h : Result n A delta seedProgram p initial final ticks) (pc : ℕ) :
    Result n A delta seedProgram p initial {final with pc:=pc} ticks := by
  have f:=h.to_frame.pc_transfer pc
  exact {h with
    reference:=f.reference h.first_selection
    meanings:=f.meanings h.first_selection
    parameter_words:=f.parameter_words h.first_selection}

end NLARootFirstIndividualCall
end

