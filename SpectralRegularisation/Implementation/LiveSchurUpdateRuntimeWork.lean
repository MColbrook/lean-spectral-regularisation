module

public import SpectralRegularisation.Implementation.LiveSchurUpdateRootWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateRuntimeWork

@[expose] public section

noncomputable section
namespace NLALiveSchurUpdateRuntime
open NLAStructuredSchurUpdateProgram NLALiveSchurUpdateProgram NLAUniformThinProductRuntime

theorem liveClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (liveClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hUpdate⟩ :=
    NLAStructuredSchurUpdateRuntime.updateClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hω,C+512,by positivity,?_⟩
  intro d hWidth
  have hV : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hV2 : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith
  have hN : (d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_right 1 d.n
  have hW : (d.w:ℝ) ≤ 16*((max 1 d.n:ℕ):ℝ) := by exact_mod_cast hWidth
  have hNW : (d.n:ℝ)*(d.w:ℝ) ≤ 16*((max 1 d.n:ℕ):ℝ)^2 := by
    calc
      _ ≤ ((max 1 d.n:ℕ):ℝ)*(16*((max 1 d.n:ℕ):ℝ)) :=
        mul_le_mul hN hW (by positivity) (by positivity)
      _ = _ := by ring
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  have hOld := hUpdate d hWidth
  dsimp only [liveClock]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hOld,hNW,hV2,hArea]

end NLALiveSchurUpdateRuntime
