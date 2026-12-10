module

/- The actual copy/query/restore clock adds only linear work to the checked
   translated-radius clock. This is not a literal quasilinear bound. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiExecutionWork
public import SpectralRegularisation.Implementation.TranslatedRadiiRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReadOnlyRadiiRuntime
open NLAReadOnlyRadiiSetup NLATranslatedRadiiRuntime

def queryConstant (M : ℕ) : ℝ := distanceConstant M+77

theorem queryConstant_positive (M : ℕ) : 0<queryConstant M := by
  have h := distanceConstant_positive M
  unfold queryConstant
  linarith

theorem clock_le_real_power (M m B : ℕ) (hM : 0<M) :
    (clock (2^M) m B:ℝ) ≤ queryConstant M*((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹)*(logSize m B:ℝ)^2 := by
  let V : ℝ := ((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹)
  let S : ℝ := (logSize m B:ℝ)
  have hN : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
  have hExponent : (1:ℝ) ≤ 1+(M:ℝ)⁻¹ := by
    have h : 0 ≤ (M:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    linarith
  have hLinear : ((m+1:ℕ):ℝ) ≤ V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hExponent
  have hV : 0 ≤ V := by dsimp [V];positivity
  have hS : (1:ℝ) ≤ S := by
    dsimp only [S]
    exact_mod_cast (show 1 ≤ logSize m B from logSize_positive m B)
  have hS2 : (1:ℝ) ≤ S^2 := by nlinarith
  have hBase : ((m+1:ℕ):ℝ) ≤ V*S^2 :=
    hLinear.trans (by nlinarith only [mul_le_mul_of_nonneg_left hS2 hV])
  have hOld := NLATranslatedRadiiRuntime.clock_le_real_power M m B hM
  have hClockEq : (clock (2^M) m B:ℝ) =
      (NLATranslatedRadiiSetup.clock (2^M) m B:ℝ)+19*((m+1:ℕ):ℝ)+58 := by
    simp only [clock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change (clock (2^M) m B:ℝ) ≤ (distanceConstant M+77)*V*S^2
  rw [hClockEq]
  change (NLATranslatedRadiiSetup.clock (2^M) m B:ℝ) ≤ distanceConstant M*V*S^2 at hOld
  nlinarith only [hOld,hBase,hN]

theorem clock_le_eight_sevenths (m B : ℕ) :
    (clock (2^7) m B:ℝ) ≤ queryConstant 7*((m+1:ℕ):ℝ)^(8/7:ℝ)*(logSize m B:ℝ)^2 := by
  have h := clock_le_real_power 7 m B (by decide)
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1 <;> norm_num

end NLAReadOnlyRadiiRuntime
end
