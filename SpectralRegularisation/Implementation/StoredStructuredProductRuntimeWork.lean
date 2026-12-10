module

public import SpectralRegularisation.Implementation.StoredStructuredProductRootWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductRuntime
open NLAStoredStructuredProductProgram NLAUniformThinProductRuntime

theorem productClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (productClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hNumerator⟩ :=
    NLAStructuredProductNumeratorRuntime.numeratorClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hω,C+200,by positivity,?_⟩
  intro d hWidth
  have hBound := hNumerator (numeratorData d) hWidth
  have hV : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hV2 : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith
  have hN : (d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_right 1 d.n
  have hNSquare : (d.n:ℝ)^2 ≤ ((max 1 d.n:ℕ):ℝ)^2 := by
    have h := Nat.mul_self_le_mul_self (le_max_right 1 d.n)
    simpa only [pow_two] using (by exact_mod_cast h :
      (d.n:ℝ)*(d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)*((max 1 d.n:ℕ):ℝ))
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  have hNode : (NLANodewiseCompleteRoot.rootClock d.n:ℝ) ≤ 57*((max 1 d.n:ℕ):ℝ)^2 := by
    exact_mod_cast NLANodewiseCompleteRoot.rootClock_quadratic d.n
  change (NLAStructuredProductNumeratorProgram.numeratorClock q R (numeratorData d):ℝ) ≤
    C*sizeWeight d.n d.w ω at hBound
  dsimp only [productClock]
  have hLength : allocationArguments.length = 33 := rfl
  rw [hLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hBound,hN,hNSquare,hV,hV2,hPower,hArea,hNode]

end NLAStoredStructuredProductRuntime
