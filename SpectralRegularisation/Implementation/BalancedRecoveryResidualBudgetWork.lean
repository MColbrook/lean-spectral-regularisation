module

public import SpectralRegularisation.Implementation.BalancedRecoveryErrorBudgetWork

@[expose] public section

/-! Dyadic residual margins, allowing the conservative cluster factor error. -/
set_option autoImplicit false
namespace NLABalancedRecoveryResidualBudget
open NLABalancedRecoveryErrorBudget

theorem power_linear (m c d : ℕ) : (2:ℝ)^(c*m+d)=((2:ℝ)^m)^c*2^d := by
  rw [Nat.mul_comm c m,pow_add,pow_mul]

theorem factor_error_small (b m : ℕ) :
    ((2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^m ≤ 1/2 := by
  calc
    ((2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^m=
        (2^(4*m)*2^m)*(1/2:ℝ)^(b+20*m+20) := by ring
    _=2^(5*m)*(1/2:ℝ)^(b+20*m+20) := by rw [←pow_add,show 4*m+m=5*m by omega]
    _ ≤ (1/2:ℝ)^1 := half_headroom _ _ _ (by omega)
    _=1/2 := by simp

theorem factor_error_le_one (b m : ℕ) :
    (2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20) ≤ 1 := by
  have hp : (1:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.zero_le m)
  have h:=mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20) by positivity)
  nlinarith [factor_error_small b m]

theorem factor_radius_margin (b m k : ℕ) (hk : k ≤ m) :
    ((2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^k<1 := by
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)).trans
    (factor_error_small b m)).trans_lt (by norm_num)

theorem quotient_radius_margin (b m n : ℕ) (hn : n ≤ m) :
    (2:ℝ)^(2*m+1)*((2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^n<1 := by
  calc
    (2:ℝ)^(2*m+1)*(2^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^n ≤
        2^(2*m+1)*(2^(4*m)*(1/2:ℝ)^(b+20*m+20))*2^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _=((2^(2*m+1)*2^(4*m))*2^m)*(1/2:ℝ)^(b+20*m+20) := by ring
    _=2^((2*m+1)+4*m+m)*(1/2:ℝ)^(b+20*m+20) := by rw [←pow_add,←pow_add]
    _=2^(7*m+1)*(1/2:ℝ)^(b+20*m+20) := by rw [show (2*m+1)+4*m+m=7*m+1 by omega]
    _ ≤ (1/2:ℝ)^1 := half_headroom _ _ _ (by omega)
    _<1 := by norm_num

theorem residual_polynomial_bound (m : ℕ) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
    e*(2:ℝ)^m+((2:ℝ)^m+e)*((2:ℝ)^(2*m+1)*e) ≤ (2:ℝ)^(3*m+4)*e := by
  let T:ℝ:=2^m
  have hT : 1 ≤ T := by
    simpa only [T,pow_zero] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.zero_le m)
  have hT3 : T ≤ T^3 := by simpa using pow_le_pow_right₀ hT (show (1:ℕ) ≤ 3 by norm_num)
  rw [power_linear m 2 1,power_linear m 3 4]
  norm_num
  change e*T+(T+e)*(T^2*2*e) ≤ T^3*16*e
  calc
    e*T+(T+e)*(T^2*2*e) ≤ e*T+(2*T)*(T^2*2*e) :=
      add_le_add (le_refl (e*T))
        (mul_le_mul_of_nonneg_right (show T+e ≤ 2*T by linarith)
          (show 0 ≤ T^2*2*e by positivity))
    _ ≤ e*T^3+(2*T)*(T^2*2*e) := add_le_add (mul_le_mul_of_nonneg_left hT3 he) (le_refl _)
    _=5*T^3*e := by ring
    _ ≤ T^3*16*e := by nlinarith [show 0 ≤ T^3*e by positivity]

theorem source_residual_budget (b m : ℕ) :
    (2:ℝ)^(3*m+4)*((2:ℝ)^(4*m)*(1/2:ℝ)^(b+20*m+20)) ≤ (1/2:ℝ)^(b+3) := by
  calc
    (2:ℝ)^(3*m+4)*(2^(4*m)*(1/2:ℝ)^(b+20*m+20))=
        (2^(3*m+4)*2^(4*m))*(1/2:ℝ)^(b+20*m+20) := by ring
    _=2^(7*m+4)*(1/2:ℝ)^(b+20*m+20) := by rw [←pow_add,show (3*m+4)+4*m=7*m+4 by omega]
    _ ≤ (1/2:ℝ)^(b+3) := half_headroom _ _ _ (by omega)

end NLABalancedRecoveryResidualBudget
