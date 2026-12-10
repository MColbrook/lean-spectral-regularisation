module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryRuntime
open NLAStructuredInverseArbitraryProgram NLAUniformThinProductRuntime

theorem clock_quadratic_overhead (q R n w : ℕ) (hw : w ≤ max 1 n) :
    clock q R n w ≤ NLAStructuredInverseDFSRootProgram.rootClock q R (Nat.clog 2 n) w+
      10000*(max 1 n)^2 := by
  have hN : n ≤ 2^Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hOne : 1 ≤ (2^Nat.clog 2 n:ℕ) := Nat.one_le_pow _ _ (by decide)
  have hWidth : w ≤ 2^Nat.clog 2 n := hw.trans (max_le hOne hN)
  have hPad := NLAStructuredInversePaddingTrace.padding_clock_quadratic n (2^Nat.clog 2 n) w hN hWidth
  have hCap : (2^Nat.clog 2 n:ℕ)<2*max 1 n := by
    simpa only [NLAFixedRankMatrixRecursion.paddedOrder] using NLAFixedRankMatrixRecursion.paddedOrder_lt 2 n (by decide)
  have hSide : (2^Nat.clog 2 n:ℕ)+1 ≤ 2*max 1 n := by omega
  have hSquare := Nat.mul_le_mul hSide hSide
  have hLog := NLAMatrixRadixPadding.paddingProgram_linear_clock 2 n (by decide)
  have hn : n ≤ max 1 n := le_max_right _ _
  have hm : 1 ≤ max 1 n := le_max_left _ _
  have hSquareN := Nat.mul_le_mul hn hn
  dsimp only [clock]
  nlinarith

theorem padded_sizeWeight (n w : ℕ) (ω : ℝ) :
    sizeWeight (2^Nat.clog 2 n) w ω ≤ 4*sizeWeight n w ω := by
  have hOne : 1 ≤ (2^Nat.clog 2 n:ℕ) := Nat.one_le_pow _ _ (by decide)
  have hCap : (2^Nat.clog 2 n:ℕ) ≤ 2*max 1 n := by
    exact (NLAFixedRankMatrixRecursion.paddedOrder_lt 2 n (by decide)).le
  have hCapReal : (((2^Nat.clog 2 n:ℕ):ℝ)) ≤ 2*((max 1 n:ℕ):ℝ) := by exact_mod_cast hCap
  have hNonneg : (0:ℝ) ≤ (((2^Nat.clog 2 n:ℕ):ℝ)) := by positivity
  have hSquare : (((2^Nat.clog 2 n:ℕ):ℝ))^2 ≤ 4*((max 1 n:ℕ):ℝ)^2 := by nlinarith
  have hPower : 0 ≤ ((max 1 w:ℕ):ℝ)^(ω-2) := Real.rpow_nonneg (by positivity) _
  have hProduct := mul_le_mul_of_nonneg_right hSquare hPower
  simp only [sizeWeight,Nat.max_eq_right hOne]
  nlinarith only [hProduct]

/-- The padding, allocation and crop clocks add only a derived quadratic
term. The strict exponent and constant are fixed before runtime dimensions. -/
theorem clock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w : ℕ, 1 ≤ w → w ≤ max 1 n →
      (clock q R n w:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ω,hTwo,hP,C,hC,hRoot⟩ :=
    NLAStructuredInverseDFSRootRuntime.rootClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hP,4*C+10000,by positivity,?_⟩
  intro n w hw hWidth
  have hRootBound := (hRoot (Nat.clog 2 n) w hw).trans
    (mul_le_mul_of_nonneg_left (padded_sizeWeight n w ω) hC.le)
  have hOverhead : (clock q R n w:ℝ) ≤
      (NLAStructuredInverseDFSRootProgram.rootClock q R (Nat.clog 2 n) w:ℝ)+10000*((max 1 n:ℕ):ℝ)^2 := by
    exact_mod_cast clock_quadratic_overhead q R n w hWidth
  have hWReal : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hPower := Real.one_le_rpow hWReal (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    simp only [sizeWeight,Nat.max_eq_right hw]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 n:ℕ):ℝ))]
  nlinarith only [hRootBound,hOverhead,hArea]

end NLAStructuredInverseArbitraryRuntime
