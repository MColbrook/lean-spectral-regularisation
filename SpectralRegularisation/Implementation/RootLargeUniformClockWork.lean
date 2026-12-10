module

public import SpectralRegularisation.Implementation.RootQueryUniformClockWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterExecutionWork
public import SpectralRegularisation.Implementation.RootRecursionPositiveMassWork

@[expose] public section

/-! Derived bounds for every instruction in the actual large-query controller.
The constants are fixed before m/B/candidate-count. The logarithms and real
powers are proof bounds. The positive recursion weight charges degree zero.
The whole recursive solver still needs concrete saved-word/global budgets. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLargeUniformClock
open NLARootQueryUniformClock

def chainCoefficient : ℝ := 10*(queryCoefficient+100)
def outerCoefficient : ℝ := 1000+2*chainCoefficient

theorem work_scale_powers (m B p : ℕ) (hp : 2≤p) :
    ((m+1:ℕ):ℝ)≤work m*(scale m B:ℝ)^p ∧
    (scale m B:ℝ)≤work m*(scale m B:ℝ)^p ∧ 1≤work m*(scale m B:ℝ)^p := by
  have hScale : 1≤scale m B := by have h:=scale_ten m B;omega
  have hNat:=(Nat.pow_le_pow_right hScale hp)
  have hReal : (scale m B:ℝ)^2≤(scale m B:ℝ)^p := by exact_mod_cast hNat
  have hw0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) (work_one m)
  have hGrow:=mul_le_mul_of_nonneg_left hReal hw0
  have h:=work_scale m B
  exact ⟨h.1.trans hGrow,h.2.1.trans hGrow,h.2.2.trans hGrow⟩

theorem chain_coefficient_positive : 0<chainCoefficient := by
  have h:=query_coefficient_positive
  dsimp only [chainCoefficient]
  linarith

theorem outer_coefficient_positive : 0<outerCoefficient := by
  have h:=chain_coefficient_positive
  dsimp only [outerCoefficient]
  linarith

theorem chain_clock (m B : ℕ) :
    (NLALargeAnnulusChainExecution.chainClock 4 m B:ℝ)≤chainCoefficient*work m*(scale m B:ℝ)^3 := by
  have hs : (1:ℝ)≤(scale m B:ℝ) := by exact_mod_cast (show 1≤scale m B by have h:=scale_ten m B;omega)
  have hl : (Nat.clog 2 (100*(m+3)):ℝ)≤(scale m B:ℝ) := by exact_mod_cast chain_depth_clog m B
  have hq:=large_query_clock m B
  have hw:=work_scale m B
  have hCube:=work_scale_powers m B 3 (by decide)
  have hA : 2+(Nat.clog 2 (100*(m+3)):ℝ)≤3*(scale m B:ℝ) := by linarith only [hl,hs]
  have hB : 3*(NLALargeAnnulusQueryCall.queryClock 4 m B:ℝ)+83≤
      (3*queryCoefficient+83)*work m*(scale m B:ℝ)^2 := by
    nlinarith only [hq,hw.2.2]
  have hMul:=mul_le_mul hA hB (by positivity) (by linarith only [hs])
  have hHead : 3*(Nat.clog 2 (100*(m+3)):ℝ)+19≤22*work m*(scale m B:ℝ)^3 := by
    linarith only [hl,hs,hCube.2.1]
  have hClock : (NLALargeAnnulusChainExecution.chainClock 4 m B:ℝ)≤
      (9*queryCoefficient+271)*work m*(scale m B:ℝ)^3 := by
    dsimp only [NLALargeAnnulusChainExecution.chainClock]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hMul,hHead]
  have hCoeff : 9*queryCoefficient+271≤chainCoefficient := by
    have h:=query_coefficient_positive
    dsimp only [chainCoefficient]
    linarith
  have hw0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) (work_one m)
  exact hClock.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoeff hw0) (show 0≤(scale m B:ℝ)^3 by positivity))

theorem round_overhead (m B n : ℕ) (hn : n≤m) :
    NLALargeAnnulusOuterBudget.roundOverhead n≤300*(m+1)*scale m B := by
  have hc:=count_clog m B n hn
  have hScale : 1≤scale m B := by have h:=scale_ten m B;omega
  have hLinear : 36*n+7≤43*(m+1) := by omega
  have hProd:=Nat.mul_le_mul hc hLinear
  have hTail : 29*n+101≤130*(m+1)*scale m B := by
    have ht : 29*n+101≤130*(m+1) := by omega
    exact ht.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (130*(m+1)) hScale)
  have hNonneg:=Nat.zero_le ((m+1)*scale m B)
  dsimp only [NLALargeAnnulusOuterBudget.roundOverhead]
  nlinarith only [hProd,hTail,hNonneg]

theorem outer_clock (m B n : ℕ) (hn : n≤m) :
    (NLALargeAnnulusOuterExecution.outerClock 4 m B n:ℝ)≤outerCoefficient*work m*(scale m B:ℝ)^4 := by
  have hs : (1:ℝ)≤(scale m B:ℝ) := by exact_mod_cast (show 1≤scale m B by have h:=scale_ten m B;omega)
  have hc : (Nat.clog 2 n:ℝ)≤(scale m B:ℝ) := by exact_mod_cast count_clog m B n hn
  have hChain:=chain_clock m B
  have hRound : (NLALargeAnnulusOuterBudget.roundOverhead n:ℝ)≤300*((m+1:ℕ):ℝ)*(scale m B:ℝ) := by
    exact_mod_cast round_overhead m B n hn
  have hLinear:=mul_le_mul_of_nonneg_right (work_linear m) (show 0≤(scale m B:ℝ) by linarith only [hs])
  have hScaleNat : 1≤scale m B := by have h:=scale_ten m B;omega
  have hNat13 : scale m B≤(scale m B)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hScaleNat (by decide : 1≤3)
  have h13 : (scale m B:ℝ)≤(scale m B:ℝ)^3 := by exact_mod_cast hNat13
  have hw0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) (work_one m)
  have hGrow:=mul_le_mul_of_nonneg_left h13 (show 0≤300*work m by positivity)
  have hRound' : (NLALargeAnnulusOuterBudget.roundOverhead n:ℝ)≤300*work m*(scale m B:ℝ)^3 := by
    nlinarith only [hRound,hLinear,hGrow]
  have hSum : (NLALargeAnnulusOuterBudget.roundOverhead n:ℝ)+
      (NLALargeAnnulusChainExecution.chainClock 4 m B:ℝ)≤(300+chainCoefficient)*work m*(scale m B:ℝ)^3 := by
    nlinarith only [hRound',hChain]
  have hBudget : (NLALargeAnnulusOuterInitialization.budget n:ℝ)≤2*(scale m B:ℝ) := by
    exact_mod_cast (show NLALargeAnnulusOuterInitialization.budget n≤2*scale m B by
      have h:=count_clog m B n hn
      dsimp only [NLALargeAnnulusOuterInitialization.budget]
      omega)
  have hTail:=mul_le_mul hBudget hSum (by positivity) (by positivity)
  have hQuartic:=work_scale_powers m B 4 (by decide)
  have hInit : 3*(Nat.clog 2 n:ℝ)+21≤24*work m*(scale m B:ℝ)^4 := by
    linarith only [hc,hs,hQuartic.2.1]
  have hClock : (NLALargeAnnulusOuterExecution.outerClock 4 m B n:ℝ)≤
      (624+2*chainCoefficient)*work m*(scale m B:ℝ)^4 := by
    dsimp only [NLALargeAnnulusOuterExecution.outerClock]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hInit,hTail]
  have hCoeff : 624+2*chainCoefficient≤outerCoefficient := by dsimp only [outerCoefficient];linarith
  exact hClock.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoeff hw0) (show 0≤(scale m B:ℝ)^4 by positivity))

theorem work_le_weight (m : ℕ) : work m≤4*NLARootRecursionPositiveMass.weight m := by
  have hBase : ((m+1:ℕ):ℝ)≤2*((max 1 m:ℕ):ℝ) := by
    exact_mod_cast (show m+1≤2*max 1 m by omega)
  have hX : (1:ℝ)≤((max 1 m:ℕ):ℝ) := by exact_mod_cast (Nat.le_max_left 1 m)
  have hPow:=Real.rpow_le_rpow (by positivity) hBase (by norm_num : (0:ℝ)≤3/2)
  have hTwo : (2:ℝ)^(3/2:ℝ)≤4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hMass : (((max 1 m:ℕ):ℝ))^(3/2:ℝ)≤(((max 1 m:ℕ):ℝ))^(19/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  calc
    work m ≤ (2*((max 1 m:ℕ):ℝ))^(3/2:ℝ) := hPow
    _ = (2:ℝ)^(3/2:ℝ)*(((max 1 m:ℕ):ℝ))^(3/2:ℝ) :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 4*(((max 1 m:ℕ):ℝ))^(19/10:ℝ) := mul_le_mul hTwo hMass (by positivity) (by norm_num)
    _ = 4*NLARootRecursionPositiveMass.weight m := rfl

theorem outer_clock_weight (m B n : ℕ) (hn : n≤m) :
    (NLALargeAnnulusOuterExecution.outerClock 4 m B n:ℝ)≤
      (4*outerCoefficient)*NLARootRecursionPositiveMass.weight m*(scale m B:ℝ)^4 := by
  have h:=outer_clock m B n hn
  have hc:=outer_coefficient_positive
  have hScale:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (work_le_weight m) hc.le) (show 0≤(scale m B:ℝ)^4 by positivity)
  exact h.trans (by convert hScale using 1 <;> ring)

end NLARootLargeUniformClock
end
