module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeCallerWork
public import SpectralRegularisation.Implementation.BrentKungRepresentativeRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeRuntime
open NLABrentKungInverseRepresentativeCost NLABrentKungInverseRepresentativeProgram
  NLABrentKungBlockRuntime NLAPolynomialClientRuntime

/-- A raw-size majorant for the actual reduction, GCD and trace counts. -/
def rateSize (NP NV e : ℕ) : ℕ := NP+NV+8*(e+1)

def clockConstant (backend : NLAExternalUniformMatrixBackend.UniformBackend) : ℝ :=
  divisionConstant 7+|NLAPolynomialFullGcdOuterRate.monicClockConstant 7|+
    NLABrentKungRepresentativeRuntime.clockConstant backend+150

theorem clockConstant_positive (backend : NLAExternalUniformMatrixBackend.UniformBackend) :
    0 < clockConstant backend := by
  have := divisionConstant_positive 7
  have := NLABrentKungRepresentativeRuntime.clockConstant_positive backend
  have := abs_nonneg (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)
  unfold clockConstant
  linarith

/-- The complete computed-inverse program has a fixed exponent below 1.69.
The additional logarithm accounts for the peer's actual outer GCD execution. -/
theorem inverseClock_bound (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (NP NV e : ℕ) (he : 0 < e) :
    inverseClock backend 7 NP NV e ≤ clockConstant backend *
      ((Nat.clog 2 (rateSize NP NV e) : ℝ)+2)^3 *
      (rateSize NP NV e : ℝ)^projectionExponent backend := by
  let U := rateSize NP NV e
  let H : ℝ := (Nat.clog 2 U : ℝ)+2
  let V : ℝ := (U : ℝ)^projectionExponent backend
  let D : ℝ := divisionConstant 7
  let G : ℝ := |NLAPolynomialFullGcdOuterRate.monicClockConstant 7|
  let C : ℝ := NLABrentKungRepresentativeRuntime.clockConstant backend
  have hU : 1 ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by dsimp [U,rateSize];omega)
  have hU0 : 0 < U := by dsimp [U,rateSize];omega
  have hGamma := projectionExponent_bounds backend
  have hH : 1 ≤ H := by dsimp [H];have := Nat.cast_nonneg (Nat.clog 2 U) (α:=ℝ);linarith
  have hH0 : 0 ≤ H := by linarith
  have hH2 : 1 ≤ H^2 := by nlinarith only [hH]
  have hH3 : 1 ≤ H^3 := by
    have h := mul_le_mul hH hH2 (by norm_num : (0 : ℝ)≤1) hH0
    nlinarith only [h]
  have hH13 : H ≤ H^3 := by
    have h := mul_le_mul_of_nonneg_left hH2 hH0
    nlinarith only [h]
  have hH23 : H^2 ≤ H^3 := by
    have h := mul_le_mul_of_nonneg_right hH (sq_nonneg H)
    nlinarith only [h]
  have hV : 1 ≤ V := Real.one_le_rpow hU (by linarith)
  have hV0 : 0 ≤ V := by linarith
  have hNat : (U : ℝ) ≤ V := by
    calc
      _=(U : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _≤V := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hD : 0 < D := divisionConstant_positive 7
  have hG : 0 ≤ G := abs_nonneg _
  have hC : 0 < C := NLABrentKungRepresentativeRuntime.clockConstant_positive backend
  have hLog (n : ℕ) (hn : n ≤ U) : (Nat.clog 2 n : ℝ)+2 ≤ H := by
    have h := Nat.clog_le_of_le_pow (hn.trans (Nat.le_pow_clog (by decide : 1<2) U))
    dsimp [H]
    exact_mod_cast Nat.add_le_add_right h 2
  have hPow (n : ℕ) (hn : n ≤ U) : (n : ℝ)^(8/7 : ℝ) ≤ V := by
    exact (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num : (0 : ℝ)≤8/7)).trans
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith : (8/7 : ℝ)≤projectionExponent backend))
  have hDivNat := NLAPolynomialRemainderUniformClock.divisionClock_le_uniform (2^7) NV (e+1) e U
    (by norm_num) (by dsimp [U,rateSize];omega) (by dsimp [U,rateSize];omega) le_rfl
  have hDiv : (NLAPolynomialRemainderNodeCalls.divisionClock (2^7) NV (e+1) e : ℝ) ≤ D*H^3*V := by
    calc
      _≤(NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U : ℝ) := by exact_mod_cast hDivNat
      _≤D*((Nat.clog 2 U : ℝ)+1)*(U : ℝ)^exponent 7 := uniformDivisionClock_le 7 U (by decide) hU0
      _≤D*H^3*V := by
        have hSmall : (U : ℝ)^exponent 7 ≤ V := by
          simpa only [exponent,Nat.cast_ofNat,show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num] using hPow U le_rfl
        have hLogSmall : (Nat.clog 2 U : ℝ)+1 ≤ H^3 := by dsimp [H] at hH13 ⊢;linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hLogSmall hD.le) hSmall (by positivity) (by positivity)
  have hSizeG : 2*((e+1)+e) ≤ U := by dsimp [U,rateSize];omega
  have hGLog := hLog _ hSizeG
  have hGCube : ((Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1)^3 ≤ H^3 := by
    have hSizePlus : 2*((e+1)+e)+1 ≤ U := by dsimp [U,rateSize];omega
    have h := hLog _ hSizePlus
    have h0 : 0 ≤ (Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1 := by positivity
    exact pow_le_pow_left₀ h0 (by linarith : (Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1 ≤ H) 3
  have hGcd : gcdClock 7 e ≤ G*H^3*V := by
    have hSmall : ((2*((e+1)+e) : ℕ) : ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent 7 ≤ V := by
      simpa only [NLAPolynomialHalfGcdProductGrowth.exponent,Nat.cast_ofNat,
        show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num] using hPow _ hSizeG
    unfold gcdClock
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)) (by positivity)) (by positivity)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hGCube hG) hSmall (by positivity) (by positivity)
  have hSizeC : NP+2*((e+1)+e)+(e+1) ≤ U := by dsimp [U,rateSize];omega
  have hRep := NLABrentKungRepresentativeRuntime.representativeClock_bound backend NP (2*((e+1)+e)) e he
  have hRepLog := hLog _ hSizeC
  have hRepLog0 : 0 ≤ (Nat.clog 2 (NP+2*((e+1)+e)+(e+1)) : ℝ)+2 := by positivity
  have hRepSquare : ((Nat.clog 2 (NP+2*((e+1)+e)+(e+1)) : ℝ)+2)^2 ≤ H^3 :=
    (pow_le_pow_left₀ hRepLog0 hRepLog 2).trans hH23
  have hRepPower : ((NP+2*((e+1)+e)+(e+1) : ℕ) : ℝ)^projectionExponent backend ≤ V :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hSizeC) (by linarith)
  have hChar : NLABrentKungRepresentativeExecution.representativeClock backend (2^7) NP (2*((e+1)+e)) e ≤ C*H^3*V := by
    exact hRep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hRepSquare hC.le) hRepPower (by positivity) (by positivity))
  have heV : (e : ℝ) ≤ V := (by exact_mod_cast (show e ≤ U by dsimp [U,rateSize];omega) : (e : ℝ)≤U).trans hNat
  have hScale : V ≤ H^3*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH3 hV0
  have hTail : 19*(e : ℝ)+86 ≤ 150*V := by linarith only [heV,hV]
  have hExpansion : inverseClock backend 7 NP NV e =
      (NLAPolynomialRemainderNodeCalls.divisionClock (2^7) NV (e+1) e : ℝ)+gcdClock 7 e+
      NLABrentKungRepresentativeExecution.representativeClock backend (2^7) NP (2*((e+1)+e)) e+19*(e : ℝ)+86 := by
    simp only [inverseClock,reductionClock,reductionAssignments,gcdAssignments,representativeAssignments,List.length_cons,List.length_nil,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [hExpansion]
  change _ ≤ (D+G+C+150)*H^3*V
  nlinarith only [hDiv,hGcd,hChar,hTail,hScale]

end NLABrentKungInverseRepresentativeRuntime
end
