module

public import SpectralRegularisation

@[expose] public section

/-! Exact dyadic headroom for coefficient-error bits in balanced recovery. -/
set_option autoImplicit false
namespace NLABalancedRecoveryErrorBudget

theorem nat_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 0<(2:ℕ)^n := by positivity
    rw [pow_succ]
    omega

theorem two_half_cancel (A C : ℕ) :
    (2:ℝ)^A*(1/2:ℝ)^(A+C)=(1/2:ℝ)^C := by
  rw [pow_add,←mul_assoc,←mul_pow]
  norm_num

theorem half_headroom (A B C : ℕ) (h : A+C ≤ B) :
    (2:ℝ)^A*(1/2:ℝ)^B ≤ (1/2:ℝ)^C := by
  calc
    (2:ℝ)^A*(1/2:ℝ)^B ≤ 2^A*(1/2:ℝ)^(A+C) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)
    _=(1/2:ℝ)^C := two_half_cancel A C

theorem exp_affine_factor_bound (m k : ℕ) (hk : k ≤ m) :
    (32:ℝ)^k*2^(k+1)*((k+1:ℕ):ℝ) ≤ 2^(7*m+2) := by
  have hcount : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast nat_le_two_pow (k+1)
  calc
    (32:ℝ)^k*2^(k+1)*((k+1:ℕ):ℝ) ≤ 32^k*2^(k+1)*2^(k+1) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _=2^(7*k+2) := by
      rw [show (32:ℝ)=2^5 by norm_num,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega
    _ ≤ 2^(7*m+2) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem log_error_small (b m k : ℕ) (hk : k ≤ m) :
    ((k+1:ℕ):ℝ)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) ≤ 1/2 := by
  have hcount : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^(m+1) := by
    exact (show ((k+1:ℕ):ℝ) ≤ 2^(k+1) by exact_mod_cast nat_le_two_pow (k+1)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    ((k+1:ℕ):ℝ)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) ≤
        2^(m+1)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ (1/2:ℝ)^1 := half_headroom _ _ _ (by omega)
    _=1/2 := by simp

theorem affine_coefficient_error_budget (b m k : ℕ) (hk : k ≤ m) :
    (32:ℝ)^k*2^(k+1)*((k+1:ℕ):ℝ)*
        (1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) ≤ (1/2:ℝ)^(b+20*m+20) := by
  calc
    (32:ℝ)^k*2^(k+1)*((k+1:ℕ):ℝ)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) ≤
        2^(7*m+2)*(1/2:ℝ)^(b+40*m+40+Nat.clog 2 (m+1)) :=
      mul_le_mul_of_nonneg_right (exp_affine_factor_bound m k hk) (by positivity)
    _ ≤ (1/2:ℝ)^(b+20*m+20) := half_headroom _ _ _ (by omega)

theorem coefficient_error_radius_two_margin (b m k : ℕ) (hk : k ≤ m) :
    (1/2:ℝ)^(b+20*m+20)*(2:ℝ)^k<1 := by
  have h := half_headroom k (b+20*m+20) 20 (by omega)
  rw [mul_comm] at h
  exact h.trans_lt (by norm_num)

end NLABalancedRecoveryErrorBudget
