module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicRuntime
open NLAExternalUniformMatrixBackend NLABrentKungCharacteristicProgram NLABrentKungBlockRuntime

def clockConstant (backend : UniformBackend) : ℝ :=
  NLABrentKungTraceRuntime.clockConstant backend+64*NLAPolynomialExpRuntime.clockConstant 7+150

theorem clockConstant_positive (backend : UniformBackend) : 0<clockConstant backend := by
  have := NLABrentKungTraceRuntime.clockConstant_positive backend
  have := NLAPolynomialExpRuntime.clockConstant_positive 7
  unfold clockConstant
  positivity

theorem side_square_bound (e : ℕ) :
    NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e := by
  have hPower : NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e=
      4^Nat.clog 4 (e+1) := NLABrentKungCapacity.side_square _
  rw [hPower]
  by_cases he : e=0
  · norm_num [he]
  · have hLarge : 1<e+1 := by omega
    have hPred := Nat.pow_pred_clog_lt_self (by decide : 1<(4:ℕ)) hLarge
    have hd := Nat.clog_pos (by decide : 1<(4:ℕ)) hLarge
    have hSucc : Nat.clog 4 (e+1)=(Nat.clog 4 (e+1)).pred+1 := (Nat.succ_pred_eq_of_pos hd).symm
    rw [hSucc,pow_succ,Nat.max_eq_right (by omega : 1≤e)]
    omega

theorem clock_decomposition (backend : UniformBackend) (radix e : ℕ) :
    characteristicClock backend radix e=NLABrentKungTraceProgram.traceClock backend radix e+
      (NLAPolynomialExpExecution.expClock radix (e+1) (e+1):ℝ)+43*(e:ℝ)+106 := by
  unfold characteristicClock
  push_cast
  ring

theorem characteristicClock_bound (backend : UniformBackend) (e : ℕ) (he : 0<e) :
    characteristicClock backend (2^7) e≤clockConstant backend*((Nat.clog 2 (e+1):ℝ)+2)^2*
      ((e+1:ℕ):ℝ)^projectionExponent backend := by
  let E : ℝ := ((e+1:ℕ):ℝ)
  let L : ℝ := (Nat.clog 2 (e+1):ℝ)+2
  let V : ℝ := E^projectionExponent backend
  have hE : 1≤E := by dsimp [E];exact_mod_cast (show 1≤e+1 by omega)
  have hL : 1≤L := by dsimp [L];have := Nat.cast_nonneg (Nat.clog 2 (e+1)) (α:=ℝ);linarith
  have hGamma := projectionExponent_bounds backend
  have hV : 1≤V := Real.one_le_rpow hE (by linarith)
  have hCT := NLABrentKungTraceRuntime.clockConstant_positive backend
  have hCE := NLAPolynomialExpRuntime.clockConstant_positive 7
  have hLL : L≤L^2 := by nlinarith
  have hL2 : 1≤L^2 := by nlinarith
  have hTrace := NLABrentKungTraceRuntime.traceClock_bound backend e he (side_square_bound e)
  have hTracePadded : NLABrentKungTraceProgram.traceClock backend (2^7) e≤
      NLABrentKungTraceRuntime.clockConstant backend*L^2*V := by
    exact hTrace.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL hCT.le) (by linarith))
  have hCover := Nat.le_pow_clog (by decide : 1<(2:ℕ)) (e+1)
  have hPower : 2*e+4≤2^(Nat.clog 2 (e+1)+2) := by
    rw [pow_add]
    norm_num
    omega
  have hLog : Nat.clog 2 (2*e+4)≤Nat.clog 2 (e+1)+2 := Nat.clog_le_of_le_pow hPower
  have hLogReal : (Nat.clog 2 (2*e+4):ℝ)+1≤2*L := by
    have h : (Nat.clog 2 (2*e+4):ℝ)≤(Nat.clog 2 (e+1):ℝ)+2 := by exact_mod_cast hLog
    dsimp [L]
    linarith
  have hLogNonneg : 0≤(Nat.clog 2 (2*e+4):ℝ)+1 := by positivity
  have hLogSquare : ((Nat.clog 2 (2*e+4):ℝ)+1)^2≤4*L^2 := by nlinarith
  have hInput : ((2*e+4:ℕ):ℝ)≤4*E := by dsimp [E];push_cast;linarith [Nat.cast_nonneg e (α:=ℝ)]
  have hAlpha : (0:ℝ)≤NLAPolynomialClientRuntime.exponent 7 := by norm_num [NLAPolynomialClientRuntime.exponent]
  have hSmall : E^NLAPolynomialClientRuntime.exponent 7≤V :=
    Real.rpow_le_rpow_of_exponent_le hE (by norm_num [NLAPolynomialClientRuntime.exponent] at *;linarith)
  have hFour : (4:ℝ)^NLAPolynomialClientRuntime.exponent 7≤16 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4)
      (by norm_num [NLAPolynomialClientRuntime.exponent] : NLAPolynomialClientRuntime.exponent 7≤(2:ℝ))
    convert h using 1; norm_num
  have hInputPower : ((2*e+4:ℕ):ℝ)^NLAPolynomialClientRuntime.exponent 7≤16*V := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg (2*e+4)) hInput hAlpha
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by linarith : 0≤E)] at h
    exact h.trans (mul_le_mul hFour hSmall (Real.rpow_nonneg (by linarith : 0≤E) _) (by norm_num))
  have hExp := NLAPolynomialExpRuntime.expClock_bound 7 (e+1) (e+1) (by decide)
  have hCount : (e+1)+(e+1)+2=2*e+4 := by omega
  rw [hCount] at hExp
  have hExpPadded : (NLAPolynomialExpExecution.expClock (2^7) (e+1) (e+1):ℝ)≤
      64*NLAPolynomialExpRuntime.clockConstant 7*L^2*V := by
    apply hExp.trans
    have hLogs := mul_le_mul_of_nonneg_left hLogSquare hCE.le
    have hBoth := mul_le_mul hLogs hInputPower
      (Real.rpow_nonneg (Nat.cast_nonneg (2*e+4)) _) (by positivity)
    nlinarith only [hBoth]
  have hEToV : E≤V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hE
      (by linarith : (1:ℝ)≤projectionExponent backend)
  have hLinear : 43*(e:ℝ)+106≤150*L^2*V := by
    have hFirst : 43*(e:ℝ)+106≤150*E := by dsimp [E];push_cast;linarith [Nat.cast_nonneg e (α:=ℝ)]
    have hSecond := mul_le_mul_of_nonneg_left hEToV (by norm_num : (0:ℝ)≤150)
    have hThird := mul_le_mul_of_nonneg_right hL2 (by linarith : 0≤150*V)
    nlinarith only [hFirst,hSecond,hThird]
  rw [clock_decomposition]
  change NLABrentKungTraceProgram.traceClock backend (2^7) e+
    (NLAPolynomialExpExecution.expClock (2^7) (e+1) (e+1):ℝ)+43*(e:ℝ)+106≤clockConstant backend*L^2*V
  unfold clockConstant
  nlinarith only [hTracePadded,hExpPadded,hLinear]

end NLABrentKungCharacteristicRuntime
