module

public import SpectralRegularisation.Implementation.BrentKungGeneralCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralRuntime
open NLAExternalUniformMatrixBackend NLABrentKungGeneralProgram NLABrentKungGeneralExecution

def rateSize (NW NV NF dw : ℕ) : ℕ := NLABrentKungRawCommonZeroRuntime.rateSize NW NV NF dw

def majorant (backend : UniformBackend) (n : ℕ) : ℝ :=
  ((Nat.clog 2 n : ℝ)+2)^3*(n : ℝ)^NLABrentKungBlockRuntime.projectionExponent backend

def clockConstant (backend : UniformBackend) : ℝ :=
  NLABrentKungRawCommonZeroRuntime.clockConstant+
    NLABrentKungInverseRepresentativeRuntime.clockConstant backend+50

theorem clockConstant_positive (backend : UniformBackend) : 0<clockConstant backend := by
  have := NLABrentKungRawCommonZeroRuntime.clockConstant_positive
  have := NLABrentKungInverseRepresentativeRuntime.clockConstant_positive backend
  unfold clockConstant
  linarith

theorem majorant_mono (backend : UniformBackend) (n m : ℕ) (h : n ≤ m) :
    majorant backend n ≤ majorant backend m := by
  have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
  have hLog : (Nat.clog 2 n : ℝ)+2 ≤ (Nat.clog 2 m : ℝ)+2 := by
    exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 h) 2
  have hCube:=pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.clog 2 n : ℝ)+2) hLog 3
  have hPower : (n : ℝ)^NLABrentKungBlockRuntime.projectionExponent backend ≤ (m : ℝ)^NLABrentKungBlockRuntime.projectionExponent backend :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast h) (by linarith)
  exact mul_le_mul hCube hPower (by positivity) (by positivity)

theorem majorant_ge_one (backend : UniformBackend) (n : ℕ) (hn : 0<n) : 1 ≤ majorant backend n := by
  have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
  have hLog : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ)+2 := by
    have := Nat.cast_nonneg (Nat.clog 2 n) (α:=ℝ)
    linarith
  have hCube:=pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hLog 3
  have hPower:=Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    (by linarith : 0 ≤ NLABrentKungBlockRuntime.projectionExponent backend)
  have h:=mul_le_mul hCube hPower (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  simpa only [one_pow,one_mul,majorant] using h

/-- All original-degree saturation, root testing, branching, inverse, trace
and exponential costs share a derived original-input-size majorant. -/
theorem generalClock_bound (backend : UniformBackend) (NW NV NF dw dd e : ℕ)
    (hCount : dw+1 ≤ NW) (hD : dd ≤ dw) (hE : e ≤ dw) :
    generalClock backend 7 NW NV NF dw dd e ≤ clockConstant backend*majorant backend (rateSize NW NV NF dw) := by
  let U:=rateSize NW NV NF dw
  have hU : 0<U := by dsimp [U,rateSize,NLABrentKungRawCommonZeroRuntime.rateSize];omega
  have hUOne : (1 : ℝ) ≤ U := by exact_mod_cast (Nat.succ_le_iff.mpr hU)
  have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
  have hPower : (U : ℝ)^(8/7 : ℝ) ≤ (U : ℝ)^NLABrentKungBlockRuntime.projectionExponent backend :=
    Real.rpow_le_rpow_of_exponent_le hUOne (by linarith)
  have hLift : NLABrentKungRawCommonZeroRuntime.majorant U ≤ majorant backend U := by
    exact mul_le_mul_of_nonneg_left hPower (by positivity)
  have hCommon : NLABrentKungRawCommonZeroExecution.rawCommonClock 7 NW NV NF dw dd ≤ NLABrentKungRawCommonZeroRuntime.clockConstant*majorant backend U :=
    (NLABrentKungRawCommonZeroRuntime.rawCommonClock_bound NW NV NF dw dd hCount hD).trans
      (mul_le_mul_of_nonneg_left hLift NLABrentKungRawCommonZeroRuntime.clockConstant_positive.le)
  have hInvSize : NLABrentKungInverseRepresentativeRuntime.rateSize NF NV e ≤ U := by
    dsimp [NLABrentKungInverseRepresentativeRuntime.rateSize,U,rateSize,
      NLABrentKungRawCommonZeroRuntime.rateSize]
    omega
  have hMajorNonneg : 0≤majorant backend U := by unfold majorant;positivity
  have hTail : max 0 (if 0<e then
      NLABrentKungInverseRepresentativeCost.inverseClock backend 7 NF NV e else 0) ≤ NLABrentKungInverseRepresentativeRuntime.clockConstant backend*majorant backend U := by
    by_cases he : 0<e
    · rw [if_pos he]
      apply max_le
      · exact mul_nonneg (NLABrentKungInverseRepresentativeRuntime.clockConstant_positive backend).le hMajorNonneg
      · apply (NLABrentKungInverseRepresentativeRuntime.inverseClock_bound backend NF NV e he).trans
        simpa only [majorant,mul_assoc] using
          mul_le_mul_of_nonneg_left (majorant_mono backend _ _ hInvSize)
            (NLABrentKungInverseRepresentativeRuntime.clockConstant_positive backend).le
    · simp only [if_neg he,max_self]
      exact mul_nonneg (NLABrentKungInverseRepresentativeRuntime.clockConstant_positive backend).le hMajorNonneg
  have hMajor:=majorant_ge_one backend U hU
  have hLength : commonAssignments.length=8 := rfl
  change generalClock backend 7 NW NV NF dw dd e≤clockConstant backend*majorant backend U
  simp only [generalClock,hLength,show (8+2 : ℕ)=10 by rfl,Nat.cast_ofNat]
  dsimp only [clockConstant]
  nlinarith only [hCommon,hTail,hMajor]

end NLABrentKungGeneralRuntime
end
