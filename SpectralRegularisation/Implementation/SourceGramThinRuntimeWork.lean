module

public import SpectralRegularisation.Implementation.SourceGramThinRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramThinRuntime
open NLASourceGramThinProgram NLAUniformThinProductRuntime

theorem clock_le_twice_skinny (q R n w : ℕ) :
    clock q R n w ≤ 2*NLASkinnyDenseProgram.rootClock q R n w := by
  dsimp [clock,NLASkinnyDenseProgram.rootClock]
  omega

/-- The adjoint formation/setup overhead is absorbed in the same strict
width exponent as the actual skinny product. The natural clock remains the
correct semantic bound outside this explicit width regime. -/
theorem clock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w, w ≤ 16*max 1 n →
      (clock q R n w:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hBound⟩ :=
    NLASkinnyDenseRuntime.rootClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hω,2*C,by positivity,?_⟩
  intro n w hWidth
  have hNat := clock_le_twice_skinny q R n w
  have hCast : (clock q R n w:ℝ) ≤ 2*(NLASkinnyDenseProgram.rootClock q R n w:ℝ) := by
    exact_mod_cast hNat
  have h := hBound n w hWidth
  calc
    (clock q R n w:ℝ) ≤ 2*(NLASkinnyDenseProgram.rootClock q R n w:ℝ) := hCast
    _ ≤ 2*(C*sizeWeight n w ω) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (2*C)*sizeWeight n w ω := (mul_assoc 2 C _).symm

end NLASourceGramThinRuntime
