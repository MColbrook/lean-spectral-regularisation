module

public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section

/-! Absorb the actually charged quadratic normalization and two compiler
transfers into the seed's original cubic/logarithmic clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedClock
open NLARootSeedOriginalLog NLARootGlobalExponentBudget NLARootCubicMainLogRate

theorem normalization_overhead (n : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) :
    1000*((n:ℝ)+1)^2+2 ≤
      1002*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := by
  have hBase : (1:ℝ) ≤ (n:ℝ)+1 := by
    have h := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [h]
  have hG : (1:ℝ) ≤ logBudget ((n:ℝ)/delta) :=
    (by norm_num : (1:ℝ) ≤ 7).trans (logBudget_ge_seven n delta hn hd hu)
  have hPow : (1:ℝ) ≤ (logBudget ((n:ℝ)/delta))^12 := one_le_pow₀ hG
  have hCube : (1:ℝ) ≤ ((n:ℝ)+1)^3 := one_le_pow₀ hBase
  have h23 : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3 := pow_le_pow_right₀ hBase (by decide)
  have hLift := mul_le_mul_of_nonneg_left hPow (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^3)
  simp only [mul_one] at hLift
  have hTwo : (1:ℝ) ≤ ((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := hCube.trans hLift
  have hSquare := h23.trans hLift
  nlinarith only [hTwo,hSquare]

theorem combined_rate (K : ℝ) (n : ℕ) (delta : ℝ) (a b ticks : ℕ)
    (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1)
    (ha : (a:ℝ) ≤ K*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12)
    (hb : b ≤ 1000*(n+1)^2) (ht : ticks ≤ a+b+2) :
    (ticks:ℝ) ≤ (K+1002)*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := by
  have hbR : (b:ℝ) ≤ 1000*((n:ℝ)+1)^2 := by exact_mod_cast hb
  have htR : (ticks:ℝ) ≤ (a:ℝ)+(b:ℝ)+2 := by exact_mod_cast ht
  have hOver := normalization_overhead n delta hn hd hu
  nlinarith only [ha,hbR,htR,hOver]

theorem combined_main_clock (K : ℝ) (n : ℕ) (delta : ℝ) (a b ticks : ℕ)
    (hK : 0 ≤ K) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1)
    (ha : (a:ℝ) ≤ K*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12)
    (hb : b ≤ 1000*(n+1)^2) (ht : ticks ≤ a+b+2) :
    (ticks:ℝ) ≤ mainLogCoefficient (K+1002) 12*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  exact (combined_rate K n delta a b ticks hn hd hu ha hb ht).trans
    (cubic_log_conversion (K+1002) 12 n delta (by linarith only [hK]) hn hd hu)

end NLARootSeedNormalizedClock
end
