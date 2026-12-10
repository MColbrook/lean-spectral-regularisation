module

/- Explicit rational margin and small-radius bounds for the computed annulus.
   The powers are specifications; the actual scan computes them by field steps. -/
public import SpectralRegularisation.Implementation.AnnulusScanClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusQueryNumerics
open NLAAnnulusNumerics NLAAnnulusInterval NLAAnnulusScanClient

def separationFraction (m : ℕ) : ℝ := (psi m-1)/(psi m+1)

theorem separationFraction_positive (m : ℕ) (hm : 2 ≤ m) : 0 < separationFraction m := by
  have hp := one_lt_psi (by omega : 0 < m)
  unfold separationFraction
  exact div_pos (by linarith) (by linarith)

theorem separationFraction_lt_one (m : ℕ) (hm : 2 ≤ m) : separationFraction m < 1 := by
  have hp := one_lt_psi (by omega : 0 < m)
  unfold separationFraction
  apply (div_lt_iff₀ (by linarith : 0 < psi m+1)).mpr
  linarith

theorem separationFraction_formula (m : ℕ) (hm : 2 ≤ m) :
    separationFraction m=1/(2097152*(m:ℝ)+1) := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ)≠0 := by linarith
  unfold separationFraction psi
  norm_num
  field_simp
  ring

theorem separationFraction_lower (m : ℕ) (hm : 2 ≤ m) :
    (1/4194304:ℝ)/(m:ℝ) ≤ separationFraction m := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [separationFraction_formula m hm,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem midpoint_margin_identities (m j : ℕ) (hm : 2 ≤ m) (eta : ℝ) :
    (1-separationFraction m)*midpoint m j eta=inner m j eta ∧
      (1+separationFraction m)*midpoint m j eta=outer m j eta := by
  have hp := one_lt_psi (by omega : 0 < m)
  have hd : psi m+1≠0 := by linarith
  have hOuter : outer m j eta=inner m j eta*psi m := by
    unfold NLAAnnulusInterval.outer NLAAnnulusInterval.inner
    rw [pow_succ]
    ring
  unfold NLAAnnulusScanClient.midpoint
  rw [hOuter]
  constructor <;> unfold separationFraction <;> field_simp <;> ring

theorem outer_lt_four (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ m) (eta : ℝ) (he : 0 < eta) :
    outer m j eta < 4*eta := by
  have hp := psi_power_lt_two (n:=3*j+1) hm (by omega)
  unfold NLAAnnulusInterval.outer
  have h := mul_lt_mul_of_pos_left hp (by positivity : 0 < 2*eta)
  nlinarith only [h]

theorem midpoint_positive_and_lt_four (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ m)
    (eta : ℝ) (he : 0 < eta) : 0 < midpoint m j eta ∧ midpoint m j eta < 4*eta := by
  obtain ⟨hL,hU⟩ := radii_strict hm he
  have hInner : 0 < inner m j eta := by
    unfold NLAAnnulusInterval.inner
    exact mul_pos (by positivity) (pow_pos (psi_positive (by omega)) _)
  exact ⟨hInner.trans hL,hU.trans (outer_lt_four m j hm hj eta he)⟩

end NLAAnnulusQueryNumerics
end
