module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeRootWork
public import SpectralRegularisation.Implementation.UniformThinProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeRuntime
open NLAThinNodeMaterializeProgram NLAUniformThinProductRuntime

theorem materializeClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (materializeClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hThin⟩ := rootClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hω,C+76,by positivity,?_⟩
  intro d hWidth
  have hBase : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hSquare : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith only [hBase]
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  have hNode : (NLANodewiseMaterializeRoot.rootClock d.n:ℝ) ≤ 45*((max 1 d.n:ℕ):ℝ)^2 := by
    exact_mod_cast NLANodewiseMaterializeRoot.rootClock_quadratic d.n
  have hThin' := hThin d.n d.w hWidth
  dsimp only [materializeClock]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hThin',hNode,hSquare,hArea]

end NLAThinNodeMaterializeRuntime
