module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateRuntime
open NLAStructuredSchurUpdateProgram NLAUniformThinProductRuntime

theorem updateClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (updateClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hω,CD,hCD,hDense⟩ := NLADenseSkinnyRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨CS,hCS,hSkinny⟩ := NLASkinnyDenseRuntime.rootClock_bound_of_dense_clock q R ω CD hTwo hCD hDense
  refine ⟨ω,hTwo,hω,2*CD+2*CS+4096,by positivity,?_⟩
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
  have hOverhead : (60:ℝ)*(d.n:ℝ)*(d.w:ℝ)+128 ≤ 4096*((max 1 d.n:ℕ):ℝ)^2 := by
    nlinarith only [hNW,hV2]
  have hD := hDense d.n d.w hWidth
  have hS := hSkinny d.n d.w hWidth
  dsimp only [updateClock]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hD,hS,hOverhead,hArea]

end NLAStructuredSchurUpdateRuntime
