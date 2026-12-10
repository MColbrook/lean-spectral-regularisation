module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryRuntimeWork

@[expose] public section

/-! The recursive inverse bound already covers every positive generator
width. Extend its ordinary padding cost to eight times the matrix order.
The clock proof below specializes the argument of
StructuredInverseArbitraryRuntimeWork with this larger padding bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open NLAStructuredInverseArbitraryProgram NLAUniformThinProductRuntime NLAStructuredInverseArbitraryRuntime

theorem wide_padding (n N w : ℕ) (hN : n ≤ N) (hw : w ≤ 8*N) :
    NLAStructuredInversePaddingProgram.clock n N w ≤ 16000*(N+1)^2 := by
  have s1 : n+w+1 ≤ 9*(N+1) := by omega
  have s2 : N+w+1 ≤ 9*(N+1) := by omega
  have ss1:=Nat.mul_le_mul s1 s1
  have ss2:=Nat.mul_le_mul s2 s2
  have nw:=Nat.mul_le_mul_left N hw
  have sub:=Nat.sub_le N n
  dsimp [NLAStructuredInversePaddingProgram.clock,NLAStructuredGeneratorColumnProgram.clock]
  nlinarith

theorem wide_padding_overhead (q R n w : ℕ) (hw : w ≤ 8*max 1 n) :
    clock q R n w ≤ NLAStructuredInverseDFSRootProgram.rootClock q R (Nat.clog 2 n) w+
      70000*(max 1 n)^2 := by
  have hN : n ≤ 2^Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hOne : 1 ≤ (2^Nat.clog 2 n:ℕ) := Nat.one_le_pow _ _ (by decide)
  have hWidth : w ≤ 8*(2^Nat.clog 2 n) := hw.trans (Nat.mul_le_mul_left 8 (max_le hOne hN))
  have hPad := wide_padding n (2^Nat.clog 2 n) w hN hWidth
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

theorem wide_structured_inverse (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w : ℕ, 1 ≤ w → w ≤ 8*max 1 n →
      (clock q R n w:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ω,hTwo,hP,C,hC,hRoot⟩ :=
    NLAStructuredInverseDFSRootRuntime.rootClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hP,4*C+70000,by positivity,?_⟩
  intro n w hw hWidth
  have hRootBound := (hRoot (Nat.clog 2 n) w hw).trans
    (mul_le_mul_of_nonneg_left (padded_sizeWeight n w ω) hC.le)
  have hOverhead : (clock q R n w:ℝ) ≤
      (NLAStructuredInverseDFSRootProgram.rootClock q R (Nat.clog 2 n) w:ℝ)+70000*((max 1 n:ℕ):ℝ)^2 := by
    exact_mod_cast wide_padding_overhead q R n w hWidth
  have hWReal : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hPower := Real.one_le_rpow hWReal (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    simp only [sizeWeight,Nat.max_eq_right hw]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 n:ℕ):ℝ))]
  nlinarith only [hRootBound,hOverhead,hArea]

end NLARootGeneralGenerator
end
