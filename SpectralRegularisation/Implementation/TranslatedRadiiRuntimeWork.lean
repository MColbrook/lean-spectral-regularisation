module

/- A derived near-linear power times log-square bound for the complete
   coefficient-to-distance program. This does not assert literal quasilinear
   multiplication. The positive integer M is fixed before runtime. -/
public import SpectralRegularisation.Implementation.TranslatedRadiiExecutionWork
public import SpectralRegularisation.Implementation.TaylorTranslationRuntimeWork

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
namespace NLATranslatedRadiiRuntime
open NLATranslatedRadiiSetup NLATaylorTranslationRuntime

def logSize (m B : ℕ) : ℕ := Nat.clog 2 (m+2)+Nat.clog 2 (B+2)+1
def distanceConstant (M : ℕ) : ℝ := 42*translationConstant M+40000

theorem logSize_positive (m B : ℕ) : 0 < logSize m B := by unfold logSize;omega

theorem distanceConstant_positive (M : ℕ) : 0 < distanceConstant M := by
  have h := translationConstant_positive M
  unfold distanceConstant
  positivity

theorem clock_le_real_power (M m B : ℕ) (hM : 0 < M) :
    (clock (2^M) m B : ℝ) ≤ distanceConstant M*((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹)*(logSize m B:ℝ)^2 := by
  let V : ℝ := ((m+1:ℕ):ℝ)^(1+(M:ℝ)⁻¹)
  let S : ℝ := logSize m B
  let T : ℝ := translationConstant M
  have hVnn : 0 ≤ V := by dsimp [V];positivity
  have hTnn : 0 ≤ T := (translationConstant_positive M).le
  have hN : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
  have hExponent : (1:ℝ) ≤ 1+(M:ℝ)⁻¹ := by
    have h : 0 ≤ (M:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    linarith
  have hLinear : ((m+1:ℕ):ℝ) ≤ V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hExponent
  have hVOne : 1 ≤ V := hN.trans hLinear
  have hMLinear : (m:ℝ) ≤ V := by
    calc
      (m:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show m ≤ m+1 by omega)
      _ ≤ V := hLinear
  have hM2 : ((m+2:ℕ):ℝ) ≤ 2*V := by
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hLinear ⊢
    linarith only [hLinear,hVOne]
  have hSOne : (1:ℝ) ≤ S := by
    dsimp only [S]
    exact_mod_cast (show 1 ≤ logSize m B from logSize_positive m B)
  have hSnn : 0 ≤ S := (by norm_num : (0:ℝ) ≤ 1).trans hSOne
  have hSS : S ≤ S^2 := by
    simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left hSOne hSnn
  have hS2One : 1 ≤ S^2 := hSOne.trans hSS
  have hBaseOne : 1 ≤ V*S^2 := by
    simpa only [one_mul] using mul_le_mul hVOne hS2One (by norm_num : (0:ℝ) ≤ 1) hVnn
  have hBaseNonneg : 0 ≤ V*S^2 := by positivity
  have hLogSmall : Nat.clog 2 m ≤ Nat.clog 2 (m+2) := Nat.clog_mono_right 2 (by omega)
  have hScanLog : ((Nat.clog 2 (m+2)+1:ℕ):ℝ) ≤ S := by
    dsimp only [S]
    exact_mod_cast (show Nat.clog 2 (m+2)+1 ≤ logSize m B by unfold logSize;omega)
  have hEndpointLog : ((Nat.clog 2 m+Nat.clog 2 (B+2)+1:ℕ):ℝ) ≤ S := by
    dsimp only [S]
    exact_mod_cast (show Nat.clog 2 m+Nat.clog 2 (B+2)+1 ≤ logSize m B by unfold logSize;omega)
  have hExponentNat : NLARootSquaringSchedule.exponent m ≤ 41*logSize m B := by
    have h := NLARootSquaringSchedule.exponent_log_bound m
    unfold logSize
    omega
  have hE : (NLARootSquaringSchedule.exponent m:ℝ) ≤ 41*S := by
    dsimp only [S]
    exact_mod_cast hExponentNat
  have hTaylor : (NLATaylorTranslationExecution.clock (2^M) m:ℝ) ≤ T*V :=
    NLATaylorTranslationRuntime.clock_le_real_power M m hM
  have hInnerNat : NLAGraeffeProgramExecution.graeffeClock (2^M) (m+1)+5 ≤
      NLATaylorTranslationExecution.clock (2^M) m := by
    unfold NLAGraeffeProgramExecution.graeffeClock NLATaylorTranslationExecution.clock
    omega
  have hInner : ((NLAGraeffeProgramExecution.graeffeClock (2^M) (m+1)+5:ℕ):ℝ) ≤ T*V := by
    calc
      _ ≤ (NLATaylorTranslationExecution.clock (2^M) m:ℝ) := by exact_mod_cast hInnerNat
      _ ≤ T*V := hTaylor
  have hTaylorB : (NLATaylorTranslationExecution.clock (2^M) m:ℝ) ≤ T*(V*S^2) := by
    have hMul := mul_le_mul_of_nonneg_left hS2One (mul_nonneg hTnn hVnn)
    nlinarith only [hTaylor,hMul]
  have hPowerB : (NLARootSquaringSchedule.exponent m:ℝ)*
      ((NLAGraeffeProgramExecution.graeffeClock (2^M) (m+1)+5:ℕ):ℝ) ≤ 41*T*(V*S^2) := by
    have hMul := mul_le_mul hE hInner (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ 41*S)
    have hScale := mul_le_mul_of_nonneg_left hSS (show 0 ≤ 41*T*V by positivity)
    nlinarith only [hMul,hScale]
  have hScanB : 200*((m+2:ℕ):ℝ)*((Nat.clog 2 (m+2)+1:ℕ):ℝ) ≤ 400*(V*S^2) := by
    have hMul := mul_le_mul hM2 hScanLog (Nat.cast_nonneg _) (show 0 ≤ 2*V by positivity)
    have hScale := mul_le_mul_of_nonneg_left hSS hVnn
    nlinarith only [hMul,hScale]
  have hEndpointB : 30000*(m:ℝ)*((Nat.clog 2 m+Nat.clog 2 (B+2)+1:ℕ):ℝ)^2 ≤ 30000*(V*S^2) := by
    have hSquare : ((Nat.clog 2 m+Nat.clog 2 (B+2)+1:ℕ):ℝ)^2 ≤ S^2 := by
      simpa only [pow_two] using mul_le_mul hEndpointLog hEndpointLog (Nat.cast_nonneg _) hSnn
    have hMul := mul_le_mul hMLinear hSquare (sq_nonneg _) hVnn
    nlinarith only [hMul]
  have hConstantB : (53:ℝ) ≤ 53*(V*S^2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hBaseOne (by norm_num : (0:ℝ) ≤ 53)
  have hClock : (clock (2^M) m B:ℝ)=
      (NLATaylorTranslationExecution.clock (2^M) m:ℝ)+
      (NLARootSquaringSchedule.exponent m:ℝ)*
        ((NLAGraeffeProgramExecution.graeffeClock (2^M) (m+1)+5:ℕ):ℝ)+
      200*((m+2:ℕ):ℝ)*((Nat.clog 2 (m+2)+1:ℕ):ℝ)+
      30000*(m:ℝ)*((Nat.clog 2 m+Nat.clog 2 (B+2)+1:ℕ):ℝ)^2+53 := by
    simp only [clock,NLAPolynomialRadiiExecution.clock,NLAGraeffeHullExecution.clock,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [hClock]
  change _ ≤ (42*T+40000)*V*S^2
  nlinarith only [hTaylorB,hPowerB,hScanB,hEndpointB,hConstantB,hBaseNonneg]

theorem clock_le_eight_sevenths (m B : ℕ) :
    (clock (2^7) m B : ℝ) ≤ distanceConstant 7*((m+1:ℕ):ℝ)^((8:ℝ)/7)*(logSize m B:ℝ)^2 := by
  convert clock_le_real_power 7 m B (by decide) using 1
  norm_num

end NLATranslatedRadiiRuntime
end
