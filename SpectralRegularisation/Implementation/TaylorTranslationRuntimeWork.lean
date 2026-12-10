module

/- A real-power upper bound on the charged complete Taylor trace. The
   positive integer M is fixed before runtime; no real power is executed. -/
public import SpectralRegularisation.Implementation.TaylorTranslationExecutionWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork

@[expose] public section

noncomputable section
namespace NLATaylorTranslationRuntime
open NLATaylorTranslationExecution NLAToomRootExecution NLAToomProductBackend

def translationConstant (M : ℕ) : ℝ := (rootConstant (2^M)*(2^M)^2 : ℕ)+100

theorem translationConstant_positive (M : ℕ) : 0 < translationConstant M := by
  unfold translationConstant
  positivity

theorem clock_le_real_power (M m : ℕ) (hM : 0 < M) :
    (clock (2^M) m : ℝ) ≤ translationConstant M*((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹) := by
  have hRoot := NLAToomBackendRuntime.rootClock_le_real_power M (m+1) hM (by omega)
  have hN : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
  have hExponent : (1:ℝ) ≤ 1+(M:ℝ)⁻¹ := by
    have hInv : 0 ≤ (M:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    linarith
  have hLinear : ((m+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hExponent
  have hOne : (1:ℝ) ≤ ((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹) := hN.trans hLinear
  simp only [clock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
  unfold translationConstant
  simp only [Nat.cast_mul]
  nlinarith only [hRoot,hLinear,hOne]

theorem clock_le_eight_sevenths (m : ℕ) :
    (clock (2^7) m : ℝ) ≤ translationConstant 7*((m+1:ℕ):ℝ)^((8:ℝ)/7) := by
  convert clock_le_real_power 7 m (by decide) using 1
  norm_num

end NLATaylorTranslationRuntime
end
