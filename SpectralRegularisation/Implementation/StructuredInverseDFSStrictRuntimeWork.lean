module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLeafBudgetWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSStrictRuntime
open NLAStructuredInverseDFSClock NLAStructuredInverseDFSLayout
  NLAStructuredInverseDFSLocalRuntime NLAStructuredInverseDFSTreeBudget
  NLAStructuredInverseDFSLeafBudget NLAUniformThinProductRuntime

/-- The dense leaf and the materialized structured phases share one strict
exponent below p. All budgets are derived from their proved actual clocks. -/
theorem exists_local_budgets (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ CL>0, ∃ CB>0,
      (∀ N w : ℕ, 1 ≤ N → 1 ≤ w → N ≤ 2*w →
        ((2+NLAStructuredInverseDFSLeaf.leafClock q R N:ℕ):ℝ) ≤ CL*sizeWeight N w ω) ∧
      (∀ n w : ℕ, 1 ≤ n → 1 ≤ w → w ≤ n →
        ((2+bodyClock q R n w 0:ℕ):ℝ) ≤ CB*sizeWeight n w ω) := by
  obtain ⟨ωD,hTwoD,hPD,CD,hCD,hDense⟩ :=
    NLAUniformGramInverseRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωS,hTwoS,hPS,CS,hCS,hSchur⟩ :=
    NLAStructuredInverseSchurRuntime.schurClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωA,hTwoA,hPA,CA,hCA,hAfter⟩ :=
    NLAStructuredInverseAfterChildRuntime.afterChildClock_strict_exponent q R p hq hRank hGap
  let ω := max ωD (max ωS ωA)
  have hD : ωD ≤ ω := le_max_left _ _
  have hS : ωS ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hA : ωA ≤ ω := (le_max_right _ _).trans (le_max_right _ _)
  have hTwo : 2<ω := hTwoD.trans_le hD
  have hP : ω<p := max_lt hPD (max_lt hPS hPA)
  refine ⟨ω,hTwo,hP,(CD+7)*(2:ℝ)^(ω-2),by positivity,CS+CA+2002,by positivity,?_,?_⟩
  · intro N w hN hw hSize
    have hNReal : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hDense0 := hDense N
    rw [Nat.max_eq_right hN] at hDense0
    have hMono := Real.rpow_le_rpow_of_exponent_le hNReal hD
    have hDense1 := hDense0.trans (mul_le_mul_of_nonneg_left hMono hCD.le)
    have hOne := Real.one_le_rpow hNReal (by linarith : 0 ≤ ω)
    have hLeaf : ((2+NLAStructuredInverseDFSLeaf.leafClock q R N:ℕ):ℝ) ≤ (CD+7)*(N:ℝ)^ω := by
      dsimp only [NLAStructuredInverseDFSLeaf.leafClock]
      push_cast
      nlinarith only [hDense1,hOne]
    have hSmall := small_leaf_power N w hN hw hSize ω hTwo.le
    calc
      ((2+NLAStructuredInverseDFSLeaf.leafClock q R N:ℕ):ℝ) ≤ (CD+7)*(N:ℝ)^ω := hLeaf
      _ ≤ (CD+7)*((2:ℝ)^(ω-2)*sizeWeight N w ω) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = ((CD+7)*(2:ℝ)^(ω-2))*sizeWeight N w ω := by ring
  · intro n w hn hw hWidth
    have hWidth' : w ≤ 16*max 1 n := by omega
    have hSchur0 := hSchur (firstData (n+n) n w 0) hWidth'
    have hAfter0 := hAfter (afterData (n+n) n w 0) hWidth'
    change (NLAStructuredInverseSchurProgram.schurClock q R (firstData (n+n) n w 0):ℝ) ≤ CS*sizeWeight n w ωS at hSchur0
    change (NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData (n+n) n w 0):ℝ) ≤ CA*sizeWeight n w ωA at hAfter0
    have hSchur1 := hSchur0.trans (mul_le_mul_of_nonneg_left
      (NLAStructuredInverseSchurRuntime.sizeWeight_mono n w ωS ω hS) hCS.le)
    have hAfter1 := hAfter0.trans (mul_le_mul_of_nonneg_left
      (NLAStructuredInverseSchurRuntime.sizeWeight_mono n w ωA ω hA) hCA.le)
    have hQuadratic := bodyClock_quadratic_overhead q R n w 0 hn hWidth
    have hOverhead : (bodyClock q R n w 0:ℝ) ≤
        (NLAStructuredInverseSchurProgram.schurClock q R (firstData (n+n) n w 0):ℝ)+
        (NLAStructuredInverseAfterChildProgram.afterChildClock q R (afterData (n+n) n w 0):ℝ)+2000*(n:ℝ)*(n:ℝ) := by
      exact_mod_cast hQuadratic
    have hWReal : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hNReal : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hPower := Real.one_le_rpow hWReal (by linarith : 0 ≤ ω-2)
    have hArea : (n:ℝ)^2 ≤ sizeWeight n w ω := by
      simp only [sizeWeight,Nat.max_eq_right hn,Nat.max_eq_right hw]
      nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg (n:ℝ))]
    have hAreaOne : (1:ℝ) ≤ sizeWeight n w ω := by nlinarith only [hArea,hNReal]
    push_cast
    nlinarith only [hSchur1,hAfter1,hOverhead,hArea,hAreaOne]

theorem treeClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ level w : ℕ, 1 ≤ w →
      (treeClock q R level w:ℝ) ≤ C*sizeWeight (2^level) w ω := by
  obtain ⟨ω,hTwo,hP,CL,hCL,CB,hCB,hLeaf,hBody⟩ := exists_local_budgets q R p hq hRank hGap
  exact ⟨ω,hTwo,hP,CL+CB,by positivity,treeClock_real_bound q R ω CL CB hCL.le hCB.le hLeaf hBody⟩

end NLAStructuredInverseDFSStrictRuntime

