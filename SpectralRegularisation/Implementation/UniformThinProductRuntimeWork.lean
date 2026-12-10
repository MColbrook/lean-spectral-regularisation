module

public import SpectralRegularisation.Implementation.UniformThinProductRootWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductRuntime
open NLAUniformThinProductSetup NLAUniformThinProductGridLoops NLAUniformThinProductRoot NLAThinProductBlocking

def sizeWeight (n w : ℕ) (ω : ℝ) : ℝ := ((max 1 n:ℕ):ℝ)^2*((max 1 w:ℕ):ℝ)^(ω-2)

theorem paddedOrder_le_seventeen (n w : ℕ) (hw : 0 < w) (hWidth : w ≤ 16*max 1 n) :
    paddedOrder n w ≤ 17*max 1 n := by
  have h := blockCount_width_lt n w hw
  have hn := le_max_right 1 n
  change blockCount n w*w ≤ _
  omega

theorem blockCount_le_order (n w : ℕ) (hw : 0 < w) : blockCount n w ≤ paddedOrder n w := by
  have h := Nat.mul_le_mul_left (blockCount n w) (show 1 ≤ w by omega)
  simpa only [paddedOrder,Nat.mul_one] using h

/-- The source Gram generator width2(k+2) is within this fixed-factor cap
whenever n≥2 and k≤n. The cap is used only for complexity, not correctness. -/
theorem source_width_bound (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) : 2*(k+2) ≤ 4*max 1 n := by
  have h := le_max_right 1 n
  omega

theorem source_intermediate_width_bound (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) : 3*(2*(k+2)) ≤ 16*max 1 n := by
  have h := source_width_bound n k hn hk
  omega

theorem weighted_tile_area (n w : ℕ) (ω : ℝ) (hw : 0 < w) (hWidth : w ≤ 16*max 1 n) :
    (blockCount n w:ℝ)^2*(w:ℝ)^ω ≤ 289*((max 1 n:ℕ):ℝ)^2*(w:ℝ)^(ω-2) := by
  have hN := paddedOrder_le_seventeen n w hw hWidth
  have hPos : (0:ℝ) < w := by exact_mod_cast hw
  have hWidthReal : (blockCount n w:ℝ)*(w:ℝ) ≤ 17*((max 1 n:ℕ):ℝ) := by exact_mod_cast hN
  have hSquare : ((blockCount n w:ℝ)*(w:ℝ))^2 ≤ (17*((max 1 n:ℕ):ℝ))^2 := by
    nlinarith only [hWidthReal,show (0:ℝ) ≤ (blockCount n w:ℝ)*(w:ℝ) by positivity]
  have hPower : (w:ℝ)^ω = (w:ℝ)^(2:ℝ)*(w:ℝ)^(ω-2) := by
    rw [←Real.rpow_add hPos]
    congr 1
    ring
  calc
    (blockCount n w:ℝ)^2*(w:ℝ)^ω = ((blockCount n w:ℝ)*(w:ℝ))^2*(w:ℝ)^(ω-2) := by rw [hPower,Real.rpow_two];ring
    _ ≤ (17*((max 1 n:ℕ):ℝ))^2*(w:ℝ)^(ω-2) :=
      mul_le_mul_of_nonneg_right hSquare (Real.rpow_nonneg (by positivity) _)
    _ = 289*((max 1 n:ℕ):ℝ)^2*(w:ℝ)^(ω-2) := by ring

/-- Quantitative clock algebra. Its square-clock premise is discharged by
the checked fixed-rank backend in rootClock_strict_exponent below. -/
theorem rootClock_bound_of_square_clock (q R : ℕ) (ω C : ℝ) (hω : 2 < ω) (hC : 0 < C)
    (hMatrix : ∀ w, (NLAUniformMatrixRoot.rootClock q R w:ℝ) ≤ C*((max 1 w:ℕ):ℝ)^ω) :
    ∃ D > 0, ∀ n w, w ≤ 16*max 1 n → (rootClock q R n w:ℝ) ≤ D*sizeWeight n w ω := by
  let D := 289*(C+182)+2572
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
    have hZero : ((8*n*n+13:ℕ):ℝ) ≤ 21*((max 1 n:ℕ):ℝ)^2 := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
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
    have hNSquareCap : (paddedOrder n w:ℝ)^2 ≤ 289*((max 1 n:ℕ):ℝ)^2 := by
      nlinarith only [hNCap,show (0:ℝ) ≤ paddedOrder n w by positivity]
    have hBaseLeSquare : ((max 1 n:ℕ):ℝ) ≤ ((max 1 n:ℕ):ℝ)^2 := by nlinarith only [hBase]
    have hOther : 8*(paddedOrder n w:ℝ)^2+9*(blockCount n w:ℝ)+27*(n:ℝ)^2+80 ≤ 2572*((max 1 n:ℕ):ℝ)^2 := by
      nlinarith only [hNSquareCap,hMCap,hNSquare,hBaseLeSquare,hBaseSquare]
    have hWeightOne := Real.one_le_rpow hWBase (by linarith : 0 ≤ ω-2)
    have hOtherWeighted : 8*(paddedOrder n w:ℝ)^2+9*(blockCount n w:ℝ)+27*(n:ℝ)^2+80 ≤
        2572*((max 1 n:ℕ):ℝ)^2*(w:ℝ)^(ω-2) :=
      hOther.trans (by nlinarith only [mul_le_mul_of_nonneg_left hWeightOne (show (0:ℝ) ≤ 2572*((max 1 n:ℕ):ℝ)^2 by positivity)])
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

end NLAUniformThinProductRuntime

