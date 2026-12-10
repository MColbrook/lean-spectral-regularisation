module

/- Reuse the accepted kernel-checked finite-write frame theorem to retain
   every parent split parameter and the ordinary input precision b. -/
public import SpectralRegularisation.Implementation.RootPrecisionCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionFrames
open DeterministicSpectralRegularisation NLARootPrecisionProgram

theorem precisionProgram_keeps_parameters (i : ℕ)
    (hi : (4400 ≤ i ∧ i ≤ 4405) ∨ i=4500) : programKeepsIndex precisionProgram i := by
  rcases hi with hi|hi
  · rcases hi with ⟨hlo,hhi⟩
    unfold programKeepsIndex
    interval_cases i <;> decide
  · subst i
    unfold programKeepsIndex
    decide

theorem precisionProgram_retained_parameters (ticks : ℕ) (initial final : MachineState)
    (he : execute precisionProgram ticks initial=some final) :
    ∀ i, (4400 ≤ i ∧ i ≤ 4405) ∨ i=4500 → final.indices i=initial.indices i := by
  intro i hi
  exact execute_keeps_index precisionProgram i ticks initial final (precisionProgram_keeps_parameters i hi) he

end NLARootPrecisionFrames
end
