module

public import SpectralRegularisation.Implementation.BrentKungTraceExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceRuntime
open NLAExternalUniformMatrixBackend NLABrentKungTraceProgram NLABrentKungBlockRuntime

def clockConstant (backend : UniformBackend) : ℝ :=
  3*NLABrentKungPowerFamiliesRuntime.clockConstant 7+projectionConstant backend+28

theorem clockConstant_positive (backend : UniformBackend) : 0<clockConstant backend := by
  have := NLABrentKungPowerFamiliesRuntime.clockConstant_positive 7
  have := projectionConstant_positive backend
  unfold clockConstant
  positivity

theorem traceClock_bound (backend : UniformBackend) (e : ℕ) (he : 0<e)
    (hSquare : NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e) :
    traceClock backend (2^7) e≤clockConstant backend*((Nat.clog 2 (e+1):ℝ)+2)*
      ((e+1:ℕ):ℝ)^projectionExponent backend := by
  let E : ℝ := (e+1:ℕ)
  let L : ℝ := (Nat.clog 2 (e+1):ℝ)+2
  let V : ℝ := E^projectionExponent backend
  have hE : 1≤E := by dsimp [E];exact_mod_cast (show 1≤e+1 by omega)
  have hL : 1≤L := by dsimp [L];have := Nat.cast_nonneg (Nat.clog 2 (e+1)) (α:=ℝ);linarith
  have hProjection := projectionExponent_bounds backend
  have hV : 1≤V := Real.one_le_rpow hE (by linarith)
  have hC := NLABrentKungPowerFamiliesRuntime.clockConstant_positive 7
  have hM := projectionConstant_positive backend
  have hFamily := NLABrentKungPowerFamiliesRuntime.fixed_seven_bound e he hSquare
  have hSmall : E^(23/14:ℝ)≤V := Real.rpow_le_rpow_of_exponent_le hE (by linarith)
  have hFamilyPadded : (NLABrentKungPowerFamiliesProgram.familiesClock (2^7) e:ℝ)≤
      3*NLABrentKungPowerFamiliesRuntime.clockConstant 7*L*V := by
    apply hFamily.trans
    exact mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hMatrix := blockClock_near_sqrt backend (NLABrentKungPowerFamiliesProgram.side e) e
    (NLABrentKungPowerFamiliesGeometry.side_positive e) hSquare
  rw [Nat.max_eq_right he] at hMatrix
  have hPower : (e:ℝ)^projectionExponent backend≤V :=
    Real.rpow_le_rpow (Nat.cast_nonneg e) (by dsimp [E];push_cast;linarith) (by linarith)
  have hMatrixPadded : NLABrentKungBlockExecution.blockClock backend (NLABrentKungPowerFamiliesProgram.side e) e≤
      projectionConstant backend*L*V := by
    have hFirst := hMatrix.trans (mul_le_mul_of_nonneg_left hPower hM.le)
    have hSecond : projectionConstant backend*V≤projectionConstant backend*L*V := by
      have h := mul_le_mul_of_nonneg_left hL (by positivity : 0≤projectionConstant backend*V)
      nlinarith only [h]
    exact hFirst.trans hSecond
  have hTail : (28:ℝ)≤28*L*V := by nlinarith only [mul_le_mul hL hV (by norm_num : (0:ℝ)≤1) (by linarith : 0≤L)]
  unfold traceClock
  have hAll : (NLABrentKungPowerFamiliesProgram.familiesClock (2^7) e:ℝ)+
      NLABrentKungBlockExecution.blockClock backend (NLABrentKungPowerFamiliesProgram.side e) e+28≤
      clockConstant backend*L*V := by
    unfold clockConstant
    nlinarith only [hFamilyPadded,hMatrixPadded,hTail]
  simpa only [L,V,E,mul_assoc] using hAll

end NLABrentKungTraceRuntime
