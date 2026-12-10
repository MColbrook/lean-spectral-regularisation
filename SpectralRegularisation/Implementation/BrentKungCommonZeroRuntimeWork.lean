module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroCallerWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroRuntime
open NLABrentKungCommonZeroProgram NLABrentKungCommonZeroExecution NLAPolynomialClientRuntime

def rateSize (NF e : ℕ) : ℕ := NF+8*(e+1)

def clockConstant : ℝ := divisionConstant 7+|NLAPolynomialFullGcdOuterRate.monicClockConstant 7|+100

theorem clockConstant_positive : 0 < clockConstant := by
  have := divisionConstant_positive 7
  have := abs_nonneg (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)
  unfold clockConstant
  linarith

theorem commonClock_expansion (power NF e : ℕ) :
    commonClock power NF e=
      (NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NF (e+1) e : ℝ)+
      NLABrentKungInverseRepresentativeCost.gcdClock power e+19*(e : ℝ)+80 := by
  simp only [commonClock,reductionAssignments,gcdAssignments,List.length_cons,List.length_nil,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The local common-zero decision includes all reduction/GCD/guard work. -/
theorem commonClock_bound (NF e : ℕ) :
    commonClock 7 NF e ≤ clockConstant*((Nat.clog 2 (rateSize NF e) : ℝ)+2)^3*
      (rateSize NF e : ℝ)^(8/7 : ℝ) := by
  let U:=rateSize NF e
  let H : ℝ := (Nat.clog 2 U : ℝ)+2
  let V : ℝ := (U : ℝ)^(8/7 : ℝ)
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
  have hD : 0 < D := divisionConstant_positive 7
  have hG : 0 ≤ G := abs_nonneg _
  have hLog (n : ℕ) (hn : n ≤ U) : (Nat.clog 2 n : ℝ)+2 ≤ H := by
    have h:=Nat.clog_le_of_le_pow (hn.trans (Nat.le_pow_clog (by decide : 1<2) U))
    dsimp [H]
    exact_mod_cast Nat.add_le_add_right h 2
  have hPow (n : ℕ) (hn : n ≤ U) : (n : ℝ)^(8/7 : ℝ) ≤ V :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  have hGSize : 2*((e+1)+e)+1 ≤ U := by dsimp [U,rateSize];omega
  have hGCube : ((Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1)^3 ≤ H^3 := by
    have h:=hLog _ hGSize
    exact pow_le_pow_left₀ (by positivity) (by linarith : (Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1 ≤ H) 3
  have hGPower : ((2*((e+1)+e) : ℕ) : ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent 7 ≤ V := by
    simpa only [NLAPolynomialHalfGcdProductGrowth.exponent,Nat.cast_ofNat,
      show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num] using hPow (2*((e+1)+e)) (by omega)
  have hGcd : NLABrentKungInverseRepresentativeCost.gcdClock 7 e ≤ G*H^3*V := by
    unfold NLABrentKungInverseRepresentativeCost.gcdClock
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self (NLAPolynomialFullGcdOuterRate.monicClockConstant 7)) (by positivity)) (by positivity)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hGCube hG) hGPower (by positivity) (by positivity)
  have hN : NF ≤ U := by dsimp [U,rateSize];omega
  have hQ : e+1 ≤ U := by dsimp [U,rateSize];omega
  have hDivNat:=NLAPolynomialRemainderUniformClock.divisionClock_le_uniform
    (2^7) NF (e+1) e U (by norm_num) hN hQ le_rfl
  have hUniform : (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U : ℝ) ≤ D*H^3*V := by
    have h:=uniformDivisionClock_le 7 U (by decide) hU0
    have hLogU : (Nat.clog 2 U : ℝ)+1 ≤ H^3 := by dsimp [H] at hH13 ⊢;linarith
    have hSame : (U : ℝ)^exponent 7=V := by
      simp only [exponent,Nat.cast_ofNat,show (1+(7 : ℝ)⁻¹)=(8/7 : ℝ) by norm_num,V]
    rw [hSame] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogU hD.le) hV0)
  have hDiv : (NLAPolynomialRemainderNodeCalls.divisionClock (2^7) NF (e+1) e : ℝ) ≤ D*H^3*V :=
    (show (NLAPolynomialRemainderNodeCalls.divisionClock (2^7) NF (e+1) e : ℝ) ≤
      (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^7) U : ℝ) by exact_mod_cast hDivNat).trans hUniform
  have heV : (e : ℝ) ≤ V := (by exact_mod_cast (show e ≤ U by dsimp [U,rateSize];omega) : (e : ℝ)≤U).trans hNat
  have hTail : 19*(e : ℝ)+80 ≤ 100*V := by linarith only [heV,hV]
  have hScale : V ≤ H^3*V := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH3 hV0
  rw [commonClock_expansion]
  change _ ≤ (D+G+100)*H^3*V
  nlinarith only [hGcd,hDiv,hTail,hScale]

end NLABrentKungCommonZeroRuntime
end
