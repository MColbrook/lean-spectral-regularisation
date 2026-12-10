module

/- Proof-producing numerical bounds for the source separating-annulus
   search. The real powers below are analysis, not instructions. -/
public import SpectralRegularisation.Implementation.RootRadiusNumericsWork
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace NLAAnnulusNumerics
open NLARootRadiusNumerics

def psi (m : ℕ) : ℝ := 1+(2^20*(m:ℝ))⁻¹

theorem power_one_add_le_inverse (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : (n:ℝ)*x < 1) :
    (1+x)^n ≤ (1-(n:ℝ)*x)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hSmall : (n:ℝ)*x < 1 := by
      push_cast at hn
      nlinarith
    have hOld : 0 < 1-(n:ℝ)*x := by linarith
    have hNew : 0 < 1-((n+1:ℕ):ℝ)*x := by linarith
    have hStep : (1-(n:ℝ)*x)⁻¹*(1+x) ≤ (1-((n+1:ℕ):ℝ)*x)⁻¹ := by
      have hFraction : (1+x)/(1-(n:ℝ)*x) ≤ 1/(1-((n+1:ℕ):ℝ)*x) := by
        apply (div_le_div_iff₀ hOld hNew).mpr
        push_cast
        nlinarith [sq_nonneg x, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg x)]
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using hFraction
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih hSmall) (by linarith)).trans hStep

theorem power_one_add_lt_two (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hn : (n:ℝ)*x < 1/2) :
    (1+x)^n < 2 := by
  have hPositive : 0 < 1-(n:ℝ)*x := by linarith
  have hInv : (1-(n:ℝ)*x)⁻¹ < 2 := by
    rw [←one_div]
    apply (div_lt_iff₀ hPositive).mpr
    linarith
  exact (power_one_add_le_inverse n x hx (by linarith)).trans_lt hInv

theorem psi_positive {m : ℕ} (hm : 0 < m) : 0 < psi m := by unfold psi;positivity

theorem one_lt_psi {m : ℕ} (hm : 0 < m) : 1 < psi m := by
  have h : 0 < (2^20*(m:ℝ))⁻¹ := by positivity
  unfold psi
  linarith

theorem psi_squared_gap {m : ℕ} (hm : 2 ≤ m) : 1+4*relativeRadiusError m < psi m^2 := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  unfold psi relativeRadiusError
  field_simp
  norm_num
  nlinarith [sq_nonneg ((m:ℝ)-1)]

theorem psi_power_lt_two {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 4*m) : psi m^n < 2 := by
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hDen : 0 < (2:ℝ)^20*(m:ℝ) := by positivity
  apply power_one_add_lt_two n ((2:ℝ)^20*(m:ℝ))⁻¹ (by positivity)
  apply (mul_inv_lt_iff₀ hDen).mpr
  have hnR : (n:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hn
  norm_num
  nlinarith

end NLAAnnulusNumerics
end
