module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorRuntime
open NLAStructuredProductNumeratorProgram NLAUniformThinProductRuntime

theorem numeratorClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (numeratorClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hω,CM,hCM,hMatrix⟩ :=
    NLAFastGramInverseRuntime.exists_matrix_clock_exponent q R p hq hRank hGap
  obtain ⟨CD,hCD,hDense⟩ := NLADenseSkinnyRuntime.rootClock_bound_of_square_clock q R ω CM hTwo hCM hMatrix
  obtain ⟨CS,hCS,hSkinny⟩ := NLASkinnyDenseRuntime.rootClock_bound_of_dense_clock q R ω CD hTwo hCD hDense
  obtain ⟨CT,hCT,hThin⟩ := NLAUniformThinProductRuntime.rootClock_bound_of_square_clock q R ω CM hTwo hCM hMatrix
  refine ⟨ω,hTwo,hω,CS+CD+2*CT+100,by positivity,?_⟩
  intro d hWidth
  have hV : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hV2 : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith
  have hNSquare : (d.n:ℝ)^2 ≤ ((max 1 d.n:ℕ):ℝ)^2 := by
    have h := Nat.mul_self_le_mul_self (le_max_right 1 d.n)
    simpa only [pow_two] using (by exact_mod_cast h :
      (d.n:ℝ)*(d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)*((max 1 d.n:ℕ):ℝ))
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  have hD := hDense d.n d.w hWidth
  have hS := hSkinny d.n d.w hWidth
  have hT := hThin d.n d.w hWidth
  dsimp only [numeratorClock]
  have hLength : allocationArguments.length = 21 := rfl
  rw [hLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hD,hS,hT,hNSquare,hV2,hArea]

end NLAStructuredProductNumeratorRuntime
