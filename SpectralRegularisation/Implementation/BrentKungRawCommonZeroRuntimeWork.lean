module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroCallerWork
public import SpectralRegularisation.Implementation.BrentKungCommonZeroRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroRuntime
open NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroExecution

def majorant (n : ℕ) : ℝ := ((Nat.clog 2 n : ℝ)+2)^3*(n : ℝ)^(8/7 : ℝ)

def rateSize (NW NV NF dw : ℕ) : ℕ := NW+NV+NF+16*(dw+1)

def clockConstant : ℝ :=
  NLABrentKungRawSaturationRuntime.clockConstant+NLABrentKungCommonZeroRuntime.clockConstant+33

theorem clockConstant_positive : 0 < clockConstant := by
  have := NLABrentKungRawSaturationRuntime.clockConstant_positive
  have := NLABrentKungCommonZeroRuntime.clockConstant_positive
  unfold clockConstant
  linarith

theorem majorant_mono (n m : ℕ) (h : n≤m) : majorant n≤majorant m := by
  have hLog : (Nat.clog 2 n : ℝ)+2 ≤ (Nat.clog 2 m : ℝ)+2 := by
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 h) 2
  have hCube:=pow_le_pow_left₀ (by positivity : 0≤(Nat.clog 2 n : ℝ)+2) hLog 3
  have hPower : (n : ℝ)^(8/7 : ℝ) ≤ (m : ℝ)^(8/7 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast h) (by norm_num : (0 : ℝ)≤8/7)
  exact mul_le_mul hCube hPower (by positivity) (by positivity)

theorem majorant_ge_one (n : ℕ) (hn : 0<n) : 1≤majorant n := by
  have hLog : (1 : ℝ)≤(Nat.clog 2 n : ℝ)+2 := by
    have := Nat.cast_nonneg (Nat.clog 2 n) (α:=ℝ)
    linarith
  have hCube:=pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1) hLog 3
  have hPower:=Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ)≤n) (by norm_num : (0 : ℝ)≤8/7)
  have h:=mul_le_mul hCube hPower (by norm_num : (0 : ℝ)≤1) (by positivity)
  simpa only [one_pow,one_mul,majorant] using h

/-- Both saturation and common-zero GCDs, all reductions and every setup and
return are charged against original raw input size. -/
theorem rawCommonClock_bound (NW NV NF dw dd : ℕ) (hCount : dw+1≤NW) (hDegree : dd≤dw) :
    rawCommonClock 7 NW NV NF dw dd ≤ clockConstant*majorant (rateSize NW NV NF dw) := by
  let U:=rateSize NW NV NF dw
  have hU : 0<U := by dsimp [U,rateSize];omega
  have hSatSize : NLABrentKungRawSaturationRuntime.rateSize NW NV dw≤U := by
    dsimp [NLABrentKungRawSaturationRuntime.rateSize,U,rateSize]
    omega
  have hCommonSize : NLABrentKungCommonZeroRuntime.rateSize NF dd≤U := by
    dsimp [NLABrentKungCommonZeroRuntime.rateSize,U,rateSize]
    omega
  have hSat : NLABrentKungRawSaturationCost.saturationClock 7 NW NV dw dd ≤
      NLABrentKungRawSaturationRuntime.clockConstant*majorant U := by
    apply (show NLABrentKungRawSaturationCost.saturationClock 7 NW NV dw dd ≤
        NLABrentKungRawSaturationRuntime.clockConstant*
          majorant (NLABrentKungRawSaturationRuntime.rateSize NW NV dw) by
      simpa only [majorant,mul_assoc] using
        NLABrentKungRawSaturationRuntime.saturationClock_bound NW NV dw dd hCount hDegree).trans
    exact mul_le_mul_of_nonneg_left (majorant_mono _ _ hSatSize)
      NLABrentKungRawSaturationRuntime.clockConstant_positive.le
  have hCommon : NLABrentKungCommonZeroExecution.commonClock 7 NF dd ≤
      NLABrentKungCommonZeroRuntime.clockConstant*majorant U := by
    apply (show NLABrentKungCommonZeroExecution.commonClock 7 NF dd ≤
        NLABrentKungCommonZeroRuntime.clockConstant*
          majorant (NLABrentKungCommonZeroRuntime.rateSize NF dd) by
      simpa only [majorant,mul_assoc] using NLABrentKungCommonZeroRuntime.commonClock_bound NF dd).trans
    exact mul_le_mul_of_nonneg_left (majorant_mono _ _ hCommonSize)
      NLABrentKungCommonZeroRuntime.clockConstant_positive.le
  have hExpand : rawCommonClock 7 NW NV NF dw dd=
      NLABrentKungRawSaturationCost.saturationClock 7 NW NV dw dd+
      NLABrentKungCommonZeroExecution.commonClock 7 NF dd+33 := by
    simp only [rawCommonClock,saturationAssignments,commonAssignments,finishAssignments,
      List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_ofNat]
    norm_num
  rw [hExpand]
  dsimp only [clockConstant]
  have hMajor:=majorant_ge_one U hU
  nlinarith only [hSat,hCommon,hMajor]

end NLABrentKungRawCommonZeroRuntime
end
