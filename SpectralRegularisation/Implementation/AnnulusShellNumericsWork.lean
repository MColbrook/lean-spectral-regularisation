module

/- Exact rational width bound for the source's no-gap shell. All powers,
   inverses and constants in this module are analysis, not machine opcodes. -/
public import SpectralRegularisation.Implementation.AnnulusNumericsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusShellNumerics
open NLAAnnulusNumerics NLARootRadiusNumerics

theorem combined_multiplier_bound (m : ℕ) (hm : 2 ≤ m) :
    psi m*(1+4*relativeRadiusError m) ≤ 1+((2:ℝ)^19*(m:ℝ))⁻¹ := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  unfold psi relativeRadiusError
  field_simp
  norm_num
  nlinarith [sq_nonneg ((m:ℝ)-1)]

theorem accumulated_error_bound (m : ℕ) (hm : 2 ≤ m) :
    ((m+1:ℕ):ℝ)*((2:ℝ)^19*(m:ℝ))⁻¹ ≤ 3/(2:ℝ)^20 := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (2:ℝ)^19*(m:ℝ) := by positivity
  rw [mul_inv_le_iff₀ hd]
  push_cast
  norm_num
  linarith

theorem enlarged_multiplier_power_bound (m : ℕ) (hm : 2 ≤ m) :
    (1+((2:ℝ)^19*(m:ℝ))⁻¹)^(m+1) ≤ 1+1/(2:ℝ)^18 := by
  let t : ℝ := ((2:ℝ)^19*(m:ℝ))⁻¹
  have hSmall : ((m+1:ℕ):ℝ)*t ≤ 3/(2:ℝ)^20 := accumulated_error_bound m hm
  have hOne : ((m+1:ℕ):ℝ)*t < 1 := by norm_num at hSmall ⊢;linarith
  have hDen : 0 < 1-((m+1:ℕ):ℝ)*t := by linarith
  have hInv : (1-((m+1:ℕ):ℝ)*t)⁻¹ ≤ 1+1/(2:ℝ)^18 := by
    rw [←one_div]
    apply (div_le_iff₀ hDen).mpr
    norm_num at hSmall ⊢
    linarith
  exact (power_one_add_le_inverse (m+1) t (by dsimp [t];positivity) hOne).trans hInv

theorem shell_width_power_bound (m : ℕ) (hm : 2 ≤ m) :
    (psi m*(1+4*relativeRadiusError m))^(m+1) ≤ 1+1/(2:ℝ)^18 := by
  have hBase := combined_multiplier_bound m hm
  have hNonneg : 0 ≤ psi m*(1+4*relativeRadiusError m) := by
    unfold psi relativeRadiusError
    positivity
  have hPower : (psi m*(1+4*relativeRadiusError m))^(m+1) ≤
      (1+((2:ℝ)^19*(m:ℝ))⁻¹)^(m+1) := by
    gcongr
  exact hPower.trans (enlarged_multiplier_power_bound m hm)

end NLAAnnulusShellNumerics
end
