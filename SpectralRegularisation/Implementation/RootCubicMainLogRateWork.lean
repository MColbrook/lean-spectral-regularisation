module

public import SpectralRegularisation.Implementation.RootSeedOriginalLogWork

@[expose] public section

/-! Convert the proof-side dyadic logarithm into the exact natural-log
clock form of Theorem1.1. Constants depend on the fixed integer degree,
not on dimension, tolerance, matrix entries or execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCubicMainLogRate
open NLARootSeedOriginalLog NLARootGlobalExponentBudget

def mainLogCoefficient (K : ℝ) (d : ℕ) : ℝ := 8*K*(8/Real.log 2)^d

theorem ratio_ge_two (n : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    (2:ℝ) ≤ (n:ℝ)/delta := by
  have hN : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ hd).mpr (by nlinarith only [hN,hu])

theorem logBudget_le_main_log (n : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) :
    logBudget ((n:ℝ)/delta) ≤ (8/Real.log 2)*Real.log ((n:ℝ)/delta) := by
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (ratio_ge_two n delta hn hd hu)
  have hOne : (1:ℝ) ≤ Real.log ((n:ℝ)/delta)/Real.log 2 :=
    (le_div_iff₀ hTwo).mpr (by simpa only [one_mul] using hLog)
  have he : (8/Real.log 2)*Real.log ((n:ℝ)/delta)=8*(Real.log ((n:ℝ)/delta)/Real.log 2) := by ring
  rw [he]
  unfold logBudget
  linarith only [hOne]

theorem main_log_coefficient_positive (K : ℝ) (d : ℕ) (hK : 0 < K) :
    0 < mainLogCoefficient K d := by
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold mainLogCoefficient
  positivity

theorem cubic_log_conversion (K : ℝ) (d n : ℕ) (delta : ℝ) (hK : 0 ≤ K)
    (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    K*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^d ≤
      mainLogCoefficient K d*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^d := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith only [hnR]
  have hN3 : ((n:ℝ)+1)^3 ≤ (2*(n:ℝ))^3 := pow_le_pow_left₀ (by positivity) hN 3
  have hG : logBudget ((n:ℝ)/delta) ≤ (8/Real.log 2)*Real.log ((n:ℝ)/delta) :=
    logBudget_le_main_log n delta hn hd hu
  have hG0 : 0 ≤ logBudget ((n:ℝ)/delta) := logBudget_nonnegative (ratio_ge_one n delta hn hd hu)
  have hGPow : (logBudget ((n:ℝ)/delta))^d ≤ ((8/Real.log 2)*Real.log ((n:ℝ)/delta))^d :=
    pow_le_pow_left₀ hG0 hG d
  calc
    _ ≤ (K*(2*(n:ℝ))^3)*((8/Real.log 2)*Real.log ((n:ℝ)/delta))^d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN3 hK) hGPow
        (pow_nonneg hG0 _) (mul_nonneg hK (by positivity))
    _=mainLogCoefficient K d*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^d := by
      unfold mainLogCoefficient
      rw [mul_pow]
      ring

end NLARootCubicMainLogRate
end
