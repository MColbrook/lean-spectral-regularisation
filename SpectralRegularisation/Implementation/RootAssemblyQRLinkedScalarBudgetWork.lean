module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedQRGeometry

/-- A deliberately weak consequence of the manuscript's much larger precision. -/
theorem residual_scalar_budget (n : ℕ) (s : ℝ) (two : 2 ≤ s) (dimension : (n : ℝ) ≤ s) :
    (n : ℝ) / s^7 + 1 / s^17 ≤ 1/5 := by
  have positive : 0 < s := by linarith
  have six : (64 : ℝ) ≤ s^6 := by
    calc
      _ = (2 : ℝ)^6 := by norm_num
      _ ≤ s^6 := pow_le_pow_left₀ (by norm_num) two 6
  have seventeen : (64 : ℝ) ≤ s^17 := by
    calc
      _ ≤ (2 : ℝ)^17 := by norm_num
      _ ≤ s^17 := pow_le_pow_left₀ (by norm_num) two 17
  have first : (n : ℝ) / s^7 ≤ 1/64 := by
    calc
      _ ≤ s / s^7 := div_le_div_of_nonneg_right dimension (by positivity)
      _ = 1 / s^6 := by field_simp <;> ring
      _ ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) six
  have second : 1 / s^17 ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) seventeen
  linarith

/-- The dyadic precision floor used for both reference bases supplies
the scalar hypotheses. All powers here are natural powers, checked by Lean. -/
theorem dyadic_residual_scalar_budget (n b : ℕ) (hn : 0 < n)
    (floor : Nat.clog 2 (2*n) ≤ b) :
    (n : ℝ) / (((2^b : ℕ) : ℝ))^7 + 1 / (((2^b : ℕ) : ℝ))^17 ≤ 1/5 := by
  have count : 2*n ≤ 2^(Nat.clog 2 (2*n)) := Nat.le_pow_clog (by decide) _
  have power : 2^(Nat.clog 2 (2*n)) ≤ 2^b := Nat.pow_le_pow_right (by decide) floor
  have natBound : 2*n ≤ 2^b := count.trans power
  apply residual_scalar_budget n (((2^b : ℕ) : ℝ))
  · exact_mod_cast (show 2 ≤ 2^b by omega)
  · exact_mod_cast (show n ≤ 2^b by omega)

end NLARootBatch.MixedQRGeometry
end
