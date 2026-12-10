module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRootWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSStrictRuntimeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRootRuntime
open NLAUniformThinProductRuntime NLAStructuredInverseDFSRootProgram

theorem rootClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ level w : ℕ, 1 ≤ w →
      (rootClock q R level w:ℝ) ≤ C*sizeWeight (2^level) w ω := by
  obtain ⟨ω,hTwo,hP,C,hC,hTree⟩ :=
    NLAStructuredInverseDFSStrictRuntime.treeClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hP,C+12,by positivity,?_⟩
  intro level w hw
  have hn : 1 ≤ 2^level := Nat.one_le_pow _ _ (by decide)
  have hnReal : (1:ℝ) ≤ ((2^level:ℕ):ℝ) := by exact_mod_cast hn
  have hwReal : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hPower := Real.one_le_rpow hwReal (by linarith : 0 ≤ ω-2)
  have hArea : (1:ℝ) ≤ sizeWeight (2^level) w ω := by
    simp only [sizeWeight,Nat.max_eq_right hn,Nat.max_eq_right hw]
    have hSq : (1:ℝ) ≤ (((2^level:ℕ):ℝ))^2 := by nlinarith
    simpa using mul_le_mul hSq hPower (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (((2^level:ℕ):ℝ)))
  have hBudget := hTree level w hw
  dsimp only [rootClock]
  push_cast
  nlinarith only [hBudget,hArea]

end NLAStructuredInverseDFSRootRuntime

