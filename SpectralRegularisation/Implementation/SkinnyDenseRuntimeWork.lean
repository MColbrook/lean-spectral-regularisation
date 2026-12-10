module

public import SpectralRegularisation.Implementation.SkinnyDenseRootWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseRuntime
open NLASkinnyDenseProgram NLAUniformThinProductRuntime

theorem rootClock_bound_of_dense_clock (q R : ℕ) (ω C : ℝ) (hω : 2 < ω) (hC : 0 < C)
    (hDense : ∀ n w, w ≤ 16*max 1 n → (NLADenseSkinnyRoot.rootClock q R n w:ℝ) ≤ C*sizeWeight n w ω) :
    ∃ D > 0, ∀ n w, w ≤ 16*max 1 n → (rootClock q R n w:ℝ) ≤ D*sizeWeight n w ω := by
  refine ⟨C+200000,by linarith,?_⟩
  intro n w hWidth
  have hv : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  have hvSquare : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ)^2 := by nlinarith
  have hCapNat : n+w+1 ≤ 18*max 1 n := by
    have hn := le_max_right 1 n
    have hOne := le_max_left 1 n
    omega
  have hCap : (n:ℝ)+(w:ℝ)+1 ≤ 18*((max 1 n:ℕ):ℝ) := by exact_mod_cast hCapNat
  have hSquare := sq_le_sq₀ (by positivity : (0:ℝ) ≤ (n:ℝ)+(w:ℝ)+1) (by positivity : (0:ℝ) ≤ 18*((max 1 n:ℕ):ℝ))
  have hSquareCap : ((n:ℝ)+(w:ℝ)+1)^2 ≤ (18*((max 1 n:ℕ):ℝ))^2 := hSquare.mpr hCap
  have hOverhead : (480:ℝ)*((n:ℝ)+(w:ℝ)+1)^2+39 ≤ 200000*((max 1 n:ℕ):ℝ)^2 := by
    nlinarith only [hSquareCap,hvSquare]
  have hWeightOne := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 w : (1:ℝ) ≤ ((max 1 w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hWeightOne (sq_nonneg ((max 1 n:ℕ):ℝ))]
  have hDenseBound := hDense n w hWidth
  dsimp only [rootClock]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [hDenseBound,hOverhead,hArea]

theorem rootClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ n w, w ≤ 16*max 1 n →
      (rootClock q R n w:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hDense⟩ := NLADenseSkinnyRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨D,hD,hBound⟩ := rootClock_bound_of_dense_clock q R ω C hTwo hC hDense
  exact ⟨ω,hTwo,hω,D,hD,hBound⟩

end NLASkinnyDenseRuntime
