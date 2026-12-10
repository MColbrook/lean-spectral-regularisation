module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightMathWork

@[expose] public section

/-! Exact squared activation test on raw real scores. No positivity of
the supplied alpha/beta words is assumed at the selector boundary. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorActivation
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector

theorem denominator_positive (initial : MachineState) (hn : 2 ≤ initial.indices 0) :
    0 < (2:ℝ)^32*(initial.indices 0:ℝ)^2 := by
  have hnR : (0:ℝ) < initial.indices 0 := by exact_mod_cast (show 0 < initial.indices 0 by omega)
  positivity

theorem active_iff_ratio (initial : MachineState) (hn : 2 ≤ initial.indices 0) (i : ℕ) :
    active initial i ↔ 256<ratioSq initial i := by
  rw [ratioSq,lt_div_iff₀ (denominator_positive initial hn)]
  unfold active
  norm_num
  constructor <;> intro h <;> nlinarith only [h]

theorem inactive_iff_ratio (initial : MachineState) (hn : 2 ≤ initial.indices 0) (i : ℕ) :
    ¬active initial i ↔ ratioSq initial i ≤ 256 := by
  rw [active_iff_ratio initial hn i,not_lt]

end NLAIndividualReferenceSelectorActivation
end
