module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationCostWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationRuntime
open NLABrentKungRawSaturationCost NLAPolynomialClientRuntime

def rateSize (NW NV d : ℕ) : ℕ := NW+NV+8*(d+1)

def clockConstant : ℝ := NLABrentKungRawPowerRuntime.clockConstant 7+
  divisionConstant 7+|NLAPolynomialFullGcdOuterRate.monicClockConstant 7|+400

theorem clockConstant_positive : 0 < clockConstant := by
  have := NLABrentKungRawPowerRuntime.clockConstant_positive 7
  have := divisionConstant_positive 7
  have := abs_nonneg (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)
  unfold clockConstant
  linarith

/-- Original-degree saturation has an executed fixed 8/7 bound. In particular,
the powering exponent is bounded using the original W degree, before removal. -/
theorem saturationClock_bound (NW NV d dg : ℕ) (hCount : d+1 ≤ NW) (hDegree : dg ≤ d) :
    saturationClock 7 NW NV d dg ≤ clockConstant*
      ((Nat.clog 2 (rateSize NW NV d) : ℝ)+2)^3*
      (rateSize NW NV d : ℝ)^(8/7 : ℝ) := by
  let U:=rateSize NW NV d
  let H : ℝ := (Nat.clog 2 U : ℝ)+2
  let V : ℝ := (U : ℝ)^(8/7 : ℝ)
  let A:=NLABrentKungRawPowerRuntime.clockConstant 7
  let D:=divisionConstant 7
  let G:=|NLAPolynomialFullGcdOuterRate.monicClockConstant 7|
  have hU0 : 0 < U := by dsimp [U,rateSize];omega
  have hU : 1 ≤ (U : ℝ) := by exact_mod_cast hU0
  have hH : 1 ≤ H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
  have hH0 : 0 ≤ H := by linarith
  have hH2 : 1 ≤ H^2 := by nlinarith only [hH]
  have hH3 : 1 ≤ H^3 := by
    have h:=mul_le_mul hH hH2 (by norm_num : (0 : ℝ)≤1) hH0
    nlinarith only [h]
  have hH13 : H ≤ H^3 := by
    have h:=mul_le_mul_of_nonneg_left hH2 hH0
    nlinarith only [h]
  have hH23 : H^2 ≤ H^3 := by
    have h:=mul_le_mul_of_nonneg_right hH (sq_nonneg H)
    nlinarith only [h]
  have hV : 1 ≤ V := Real.one_le_rpow hU (by norm_num)
  have hV0 : 0 ≤ V := by linarith
  have hNat : (U : ℝ) ≤ V := by
    simpa only [exponent,Nat.cast_ofNat,show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num] using
      natural_le_power 7 U (by omega)
  have hA : 0 < A := NLABrentKungRawPowerRuntime.clockConstant_positive 7
  have hD : 0 < D := divisionConstant_positive 7
  have hG : 0 ≤ G := abs_nonneg _
  have hLog (n : ℕ) (hn : n ≤ U) : (Nat.clog 2 n : ℝ)+2 ≤ H := by
    have h:=Nat.clog_le_of_le_pow (hn.trans (Nat.le_pow_clog (by decide : 1<2) U))
    dsimp [H]
    exact_mod_cast Nat.add_le_add_right h 2
  have hPow (n : ℕ) (hn : n ≤ U) : (n : ℝ)^(8/7 : ℝ) ≤ V :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  have hRaw:=NLABrentKungRawPowerRuntime.fixed_seven_bound NW NV d hCount
  have hRawSize : NW+NV+2 ≤ U := by dsimp [U,rateSize];omega
  have hRawSquare : ((Nat.clog 2 (NW+NV+2) : ℝ)+2)^2 ≤ H^3 :=
    (pow_le_pow_left₀ (by positivity) (hLog _ hRawSize) 2).trans hH23
  have hPower : (NLABrentKungRawPowerRuntime.rawClock (2^7) NW NV d : ℝ) ≤ A*H^3*V :=
    hRaw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hRawSquare hA.le)
      (hPow _ hRawSize) (by positivity) (by positivity))
  have hGSize : 2*((d+1)+d)+1 ≤ U := by dsimp [U,rateSize];omega
  have hGCube : ((Nat.clog 2 (2*((d+1)+d)+1) : ℝ)+1)^3 ≤ H^3 := by
    have h:=hLog _ hGSize
    exact pow_le_pow_left₀ (by positivity) (by linarith : (Nat.clog 2 (2*((d+1)+d)+1) : ℝ)+1 ≤ H) 3
  have hGPower : ((2*((d+1)+d) : ℕ) : ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent 7 ≤ V := by
    simpa only [NLAPolynomialHalfGcdProductGrowth.exponent,Nat.cast_ofNat,
      show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num] using hPow (2*((d+1)+d)) (by omega)
  have hGcd : NLABrentKungInverseRepresentativeCost.gcdClock 7 d ≤ G*H^3*V := by
    unfold NLABrentKungInverseRepresentativeCost.gcdClock
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)) (by positivity)) (by positivity)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hGCube hG) hGPower (by positivity) (by positivity)
  have hN : d+1 ≤ U := by dsimp [U,rateSize];omega
  have hQ : dg+1 ≤ U := by omega
  have hDivNat:=divisionClock_le_uniform 7 (d+1) (dg+1) dg U (by norm_num) hN hQ le_rfl
  have hUniform : (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U : ℝ) ≤ D*H^3*V := by
    have h:=uniformDivisionClock_le 7 U (by decide) hU0
    have hLogU : (Nat.clog 2 U : ℝ)+1 ≤ H^3 := by dsimp [H] at hH13 ⊢;linarith
    have hSame : (U : ℝ)^exponent 7=V := by
      simp only [exponent,Nat.cast_ofNat,show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num,V]
    rw [hSame] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogU hD.le) hV0)
  have hDiv : (NLABrentKungRawSaturationDivisionCall.divisionClock 7 (d+1) (dg+1) dg : ℝ) ≤
      D*H^3*V+200*(U : ℝ) := by
    have h : (NLABrentKungRawSaturationDivisionCall.divisionClock 7 (d+1) (dg+1) dg : ℝ) ≤
        (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U : ℝ)+200*(U : ℝ) := by exact_mod_cast hDivNat
    linarith
  have hP : NLAPolynomialRemainderNodeCalls.workCapacity (d+1) dg ≤ 2*U :=
    (NLAPolynomialRemainderNodeBounds.workCapacity_upper (d+1) dg).le.trans
      (Nat.mul_le_mul_left 2 (max_le (by omega) (max_le hQ ((Nat.sub_le _ _).trans hN))))
  have hPReal : (NLAPolynomialRemainderNodeCalls.workCapacity (d+1) dg : ℝ) ≤ 2*(U : ℝ) := by exact_mod_cast hP
  have hTail : 200*(U : ℝ)+30*(NLAPolynomialRemainderNodeCalls.workCapacity (d+1) dg : ℝ)+68 ≤ 400*V := by
    linarith only [hPReal,hNat,hV]
  have hScale : V ≤ H^3*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH3 hV0
  rw [saturationClock_expansion]
  change _ ≤ (A+D+G+400)*H^3*V
  nlinarith only [hPower,hGcd,hDiv,hTail,hScale]

end NLABrentKungRawSaturationRuntime
end
