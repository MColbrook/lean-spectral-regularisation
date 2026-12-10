module

public import SpectralRegularisation.Implementation.DenseSkinnyRootWork
public import SpectralRegularisation.Implementation.UniformThinProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyRuntime
open NLADenseSkinnySetup NLADenseSkinnyGridLoops NLADenseSkinnyRoot NLAThinProductBlocking
open NLAUniformThinProductRuntime

/-- Quantitative clock algebra. Its square-clock premise is discharged by
the checked fixed-rank backend in rootClock_strict_exponent below. -/
theorem rootClock_bound_of_square_clock (q R : ℕ) (ω C : ℝ) (hω : 2 < ω) (hC : 0 < C)
    (hMatrix : ∀ w, (NLAUniformMatrixRoot.rootClock q R w:ℝ) ≤ C*((max 1 w:ℕ):ℝ)^ω) :
    ∃ D > 0, ∀ n w, w ≤ 16*max 1 n → (rootClock q R n w:ℝ) ≤ D*sizeWeight n w ω := by
  let D := 289*(C+182)+4096
  have hD : 0 < D := by dsimp only [D];positivity
  have hD21 : (21:ℝ) ≤ D := by dsimp only [D];linarith
  refine ⟨D,hD,?_⟩
  intro n w hWidth
  have hBase : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  have hBaseSquare : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ)^2 := by nlinarith only [hBase]
  have hNSquare : (n:ℝ)^2 ≤ ((max 1 n:ℕ):ℝ)^2 := by
    have h := Nat.mul_self_le_mul_self (le_max_right 1 n)
    simpa only [pow_two] using (by exact_mod_cast h : (n:ℝ)*(n:ℝ) ≤ ((max 1 n:ℕ):ℝ)*((max 1 n:ℕ):ℝ))
  by_cases hwZero : w = 0
  · subst w
    have hZero : ((8*n*0+13:ℕ):ℝ) ≤ 21*((max 1 n:ℕ):ℝ)^2 := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      nlinarith only [hNSquare,hBaseSquare]
    have hBound := hZero.trans (mul_le_mul_of_nonneg_right hD21 (sq_nonneg ((max 1 n:ℕ):ℝ)))
    simpa only [rootClock,ite_true,sizeWeight,show max 1 0 = 1 by decide,Nat.cast_one,Real.one_rpow,mul_one] using hBound
  · have hw : 0 < w := by omega
    have hWBase : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hWPowerOne := Real.one_le_rpow hWBase (by linarith : 0 ≤ ω)
    have hWPowerTwo : (w:ℝ)^2 ≤ (w:ℝ)^ω := by
      simpa only [Real.rpow_two,pow_two] using Real.rpow_le_rpow_of_exponent_le hWBase (by linarith : (2:ℝ) ≤ ω)
    have hMatrixW : (NLAUniformMatrixRoot.rootClock q R w:ℝ) ≤ C*(w:ℝ)^ω := by
      simpa only [Nat.max_eq_right hw] using hMatrix w
    have hIteration : (iterationClock q R w:ℝ) ≤ (C+182)*(w:ℝ)^ω := by
      dsimp only [iterationClock,NLAThinTileInputs.tileClock]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      nlinarith only [hMatrixW,hWPowerTwo,hWPowerOne]
    have hArea := weighted_tile_area n w ω hw hWidth
    have hMain : (blockCount n w:ℝ)^2*(iterationClock q R w:ℝ) ≤
        (C+182)*(289*((max 1 n:ℕ):ℝ)^2*(w:ℝ)^(ω-2)) := by
      calc
        _ ≤ (blockCount n w:ℝ)^2*((C+182)*(w:ℝ)^ω) := mul_le_mul_of_nonneg_left hIteration (sq_nonneg _)
        _ = (C+182)*((blockCount n w:ℝ)^2*(w:ℝ)^ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hArea (by positivity)
    have hNCap : (paddedOrder n w:ℝ) ≤ 17*((max 1 n:ℕ):ℝ) := by exact_mod_cast paddedOrder_le_seventeen n w hw hWidth
    have hMCap : (blockCount n w:ℝ) ≤ 17*((max 1 n:ℕ):ℝ) := by
      have hMCast : (blockCount n w:ℝ) ≤ (paddedOrder n w:ℝ) := by exact_mod_cast blockCount_le_order n w hw
      exact hMCast.trans hNCap
    have hWCap : (w:ℝ) ≤ 16*((max 1 n:ℕ):ℝ) := by exact_mod_cast hWidth
    have hNRaw : (n:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_right 1 n
    have hAreaNW : (paddedOrder n w:ℝ)*(w:ℝ) ≤ 272*((max 1 n:ℕ):ℝ)^2 := by
      calc
        _ ≤ (17*((max 1 n:ℕ):ℝ))*(16*((max 1 n:ℕ):ℝ)) :=
          mul_le_mul hNCap hWCap (by positivity) (by positivity)
        _ = _ := by ring
    have hAreaRaw : (n:ℝ)*(w:ℝ) ≤ 16*((max 1 n:ℕ):ℝ)^2 := by
      calc
        _ ≤ ((max 1 n:ℕ):ℝ)*(16*((max 1 n:ℕ):ℝ)) :=
          mul_le_mul hNRaw hWCap (by positivity) (by positivity)
        _ = _ := by ring
    have hBaseLeSquare : ((max 1 n:ℕ):ℝ) ≤ ((max 1 n:ℕ):ℝ)^2 := by nlinarith only [hBase]
    have hOther : 8*(paddedOrder n w:ℝ)*(w:ℝ)+9*(blockCount n w:ℝ)+12*(n:ℝ)*(w:ℝ)+80 ≤ 4096*((max 1 n:ℕ):ℝ)^2 := by
      nlinarith only [hAreaNW,hAreaRaw,hMCap,hBaseLeSquare,hBaseSquare]
    have hWeightOne := Real.one_le_rpow hWBase (by linarith : 0 ≤ ω-2)
    have hOtherWeighted : 8*(paddedOrder n w:ℝ)*(w:ℝ)+9*(blockCount n w:ℝ)+12*(n:ℝ)*(w:ℝ)+80 ≤
        4096*((max 1 n:ℕ):ℝ)^2*(w:ℝ)^(ω-2) :=
      hOther.trans (by nlinarith only [mul_le_mul_of_nonneg_left hWeightOne (show (0:ℝ) ≤ 4096*((max 1 n:ℕ):ℝ)^2 by positivity)])
    rw [rootClock,ite_eq_right hwZero]
    dsimp only [positiveClock,sizeWeight,D]
    rw [Nat.max_eq_right hw]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith only [hMain,hOtherWeighted]

theorem rootClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ n w, w ≤ 16*max 1 n →
      (rootClock q R n w:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hMatrix⟩ := NLAFastGramInverseRuntime.exists_matrix_clock_exponent q R p hq hRank hGap
  obtain ⟨D,hD,hBound⟩ := rootClock_bound_of_square_clock q R ω C hTwo hC hMatrix
  exact ⟨ω,hTwo,hω,D,hD,hBound⟩

end NLADenseSkinnyRuntime


