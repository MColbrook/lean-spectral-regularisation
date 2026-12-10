module

public import SpectralRegularisation.Implementation.RootIndividualRootLogAbsorptionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

theorem binary_clog_real_bound (n : ℕ) (hn : 1≤n) :
    (Nat.clog 2 n:ℝ)≤1+Real.log (n:ℝ)/Real.log 2 := by
  have two : 0<Real.log 2:=Real.log_pos (by norm_num)
  cases eq : Nat.clog 2 n with
  | zero =>
    have pos : 0≤Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn)
    simp only [eq,Nat.cast_zero]
    positivity
  | succ k =>
    have small : 2^k<n:=Nat.pow_lt_of_lt_clog (by omega)
    have lt : Real.log ((2:ℝ)^k)<Real.log (n:ℝ):=
      Real.log_lt_log (by positivity) (by exact_mod_cast small)
    rw [Real.log_pow] at lt
    have cap : (k:ℝ)≤Real.log (n:ℝ)/Real.log 2:=
      (le_div_iff₀ two).mpr (le_of_lt lt)
    simp only [eq,Nat.cast_add,Nat.cast_one]
    linarith

theorem binary_clog_mul (a b : ℕ) :
    Nat.clog 2 (a*b)≤Nat.clog 2 a+Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)

theorem binary_clog_pow (a k : ℕ) : Nat.clog 2 (a^k)≤k*Nat.clog 2 a := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm k, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) k

/-- A polynomial bound on the actual precision/address input yields the
logarithmic premise needed by root_log_power_absorption. -/
theorem polynomial_input_log {n L input : ℕ} (F a b : ℕ) (hn : 1≤n) (hL : 1≤L)
    (cap : input≤F*n^a*L^b) :
    (Nat.clog 2 input+1:ℝ)≤(Nat.clog 2 F+a+b+1:ℕ)+
      ((a:ℝ)/Real.log 2)*Real.log (n:ℝ)+((b:ℝ)/Real.log 2)*Real.log (L:ℝ) := by
  have first:=Nat.clog_mono_right 2 cap
  have m1:=binary_clog_mul (F*n^a) (L^b)
  have m2:=binary_clog_mul F (n^a)
  have p1:=binary_clog_pow n a
  have p2:=binary_clog_pow L b
  have discrete : Nat.clog 2 input+1≤Nat.clog 2 F+a*Nat.clog 2 n+b*Nat.clog 2 L+1:=by omega
  have lifted : (Nat.clog 2 input+1:ℝ)≤(Nat.clog 2 F:ℝ)+(a:ℝ)*(Nat.clog 2 n:ℝ)+
      (b:ℝ)*(Nat.clog 2 L:ℝ)+1:=by exact_mod_cast discrete
  have cn:=mul_le_mul_of_nonneg_left (binary_clog_real_bound n hn) (Nat.cast_nonneg a : (0:ℝ)≤a)
  have cl:=mul_le_mul_of_nonneg_left (binary_clog_real_bound L hL) (Nat.cast_nonneg b : (0:ℝ)≤b)
  calc
    _≤(Nat.clog 2 F:ℝ)+(a:ℝ)*(1+Real.log (n:ℝ)/Real.log 2)+
        (b:ℝ)*(1+Real.log (L:ℝ)/Real.log 2)+1:=by nlinarith only [lifted,cn,cl]
    _=_:=by push_cast;ring

end NLARootIndividualReference
end
