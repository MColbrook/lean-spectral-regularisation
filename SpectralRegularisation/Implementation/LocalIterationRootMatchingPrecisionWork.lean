module

public import SpectralRegularisation.Implementation.LocalIterationRootMatchingMathWork

@[expose] public section

/-! Explicit dyadic precision for H^(-60n) matched-root accuracy. This file
bounds a mathematical request; executing its natural-register computation
and deriving H and T from the retained iteration state remain separate. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRootMatchingPrecision

def request (n T : ℕ) : ℕ := n*(60*n*T+T+4)

theorem request_floor (n T : ℕ) (hn : 0 < n) : 3*n+1 ≤ request n T := by
  unfold request
  calc
    3*n+1 ≤ n*4 := by omega
    _ ≤ n*(60*n*T+T+4) := Nat.mul_le_mul_left n (by omega)

theorem coefficient_error_power (n T bits : ℕ) (hb : request n T ≤ bits) :
    (2:ℝ)^n*(1/2:ℝ)^bits ≤ ((1/2:ℝ)^(60*n*T+T+3))^n := by
  have hb' : (60*n*T+T+3+1)*n ≤ bits := by
    unfold request at hb
    nlinarith
  calc
    _ ≤ (2:ℝ)^n*(1/2:ℝ)^((60*n*T+T+3+1)*n) :=
      mul_le_mul_of_nonneg_left (NLARootStableResult.half_pow_antitone _ _ hb') (by positivity)
    _ = ((1/2:ℝ)^(60*n*T+T+3))^n := by
      rw [pow_mul,←mul_pow,pow_succ]
      congr 1
      ring

theorem matching_error_le_inverse_power (n T bits : ℕ) (hn : 0 < n)
    (H : ℝ) (hH : 0 < H) (hN : (n:ℝ) ≤ (2:ℝ)^T) (hCap : H ≤ (2:ℝ)^T)
    (hb : request n T ≤ bits) :
    8*(n:ℝ)*((2:ℝ)^n*(1/2:ℝ)^bits)^((n:ℝ)⁻¹) ≤ (H^(60*n))⁻¹ := by
  let t:=60*n*T+T+3
  have hRoot : ((2:ℝ)^n*(1/2:ℝ)^bits)^((n:ℝ)⁻¹) ≤ (1/2:ℝ)^t := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    exact coefficient_error_power n T bits hb
  have hCoefficient : 8*(n:ℝ) ≤ (2:ℝ)^(T+3) := by
    rw [pow_add]
    norm_num
    nlinarith [hN]
  have hCancel : (2:ℝ)^(T+3)*(1/2:ℝ)^(T+3)=1 := by
    rw [←mul_pow]
    norm_num
  have hPoint : (2:ℝ)^(T+3)*(1/2:ℝ)^t=(1/2:ℝ)^(60*n*T) := by
    dsimp [t]
    rw [show 60*n*T+T+3=60*n*T+(T+3) by omega,pow_add]
    calc
      _ = ((2:ℝ)^(T+3)*(1/2:ℝ)^(T+3))*(1/2:ℝ)^(60*n*T) := by ring
      _ = _ := by rw [hCancel,one_mul]
  have hDyadic : (1/2:ℝ)^(60*n*T)=(((2:ℝ)^T)⁻¹)^(60*n) := by
    simp only [one_div,inv_pow,←pow_mul]
    congr 2
    ring
  have hInverse : ((2:ℝ)^T)⁻¹ ≤ H⁻¹ :=
    (inv_le_inv₀ (by positivity) hH).mpr hCap
  calc
    _ ≤ 8*(n:ℝ)*(1/2:ℝ)^t := mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ ≤ (2:ℝ)^(T+3)*(1/2:ℝ)^t := mul_le_mul_of_nonneg_right hCoefficient (by positivity)
    _ = (1/2:ℝ)^(60*n*T) := hPoint
    _ = (((2:ℝ)^T)⁻¹)^(60*n) := hDyadic
    _ ≤ (H⁻¹)^(60*n) := pow_le_pow_left₀ (by positivity) hInverse _
    _ = (H^(60*n))⁻¹ := inv_pow _ _

end NLALocalIterationRootMatchingPrecision
end

