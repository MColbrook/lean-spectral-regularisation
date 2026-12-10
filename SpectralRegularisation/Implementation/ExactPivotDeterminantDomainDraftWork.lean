module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantContractDraftWork

@[expose] public section

/-! Memory-frame and domain lemmas for determinant executions. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLARealRegisterFrames

theorem successful_execution_divisions_defined (p : Program) (s final : MachineState)
    (ticks : ℕ) (hRun : execute p ticks s=some final) : DivisionsDefined p s ticks := by
  intro t ht u hPrefix dst numerator denominator next hOp
  intro hZero
  have hBad : step p u=none := by simp [step,hOp,hZero]
  obtain ⟨remaining,hTicks⟩ : ∃ remaining,ticks=t+(remaining+1) :=
    ⟨ticks-t-1,by omega⟩
  rw [hTicks,execute_add,hPrefix,Option.bind_some,execute,hBad] at hRun
  simp at hRun

theorem determinant_index_writes : programIndexWritesBelow determinantProgram 42700 := by
  unfold programIndexWritesBelow
  decide

theorem determinant_real_writes : programRealWritesBelow determinantProgram 32 := by
  unfold programRealWritesBelow
  decide

theorem determinant_high_frames (s final : MachineState) (ticks : ℕ)
    (hRun : execute determinantProgram ticks s=some final) :
    (∀ i : ℕ,42700 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → final.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices determinantProgram 42700 ticks s final determinant_index_writes hRun,
    execute_keeps_large_reals determinantProgram 32 ticks s final determinant_real_writes hRun⟩

end NLAExactPivotDeterminantDraft
