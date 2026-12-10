module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Cost absorption for the actually charged first-selection helpers. The
least-level hypothesis is supplied by the executed seed counter in the
literal endpoint, not by a runtime logarithm or an arbitrary-L clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open NLARootSeedOriginalLog NLARootGlobalExponentBudget NLARootCubicMainLogRate

theorem extra_clock_polynomial (n L : ℕ) :
    extraClock n L ≤ 3000000*(n+1)^2*(L+1) := by
  have hN : 1 ≤ n+1 := by omega
  have hL : 1 ≤ L+1 := by omega
  have hSquare : 1 ≤ (n+1)^2 := one_le_pow₀ hN
  have hNSquare : n+1 ≤ (n+1)^2 := by nlinarith
  have h0 : 1 ≤ (n+1)^2*(L+1) := Nat.mul_le_mul hSquare hL
  have h1 : n+1 ≤ (n+1)^2*(L+1) := hNSquare.trans
    (by nlinarith only [hL,Nat.zero_le ((n+1)^2)])
  have h2 : L+1 ≤ (n+1)^2*(L+1) := by nlinarith only [hSquare,Nat.zero_le (L+1)]
  have h3 : (n+1)^2 ≤ (n+1)^2*(L+1) := by nlinarith only [hL,Nat.zero_le ((n+1)^2)]
  have h4 : (n+1)*n*L ≤ (n+1)^2*(L+1) := by
    have ha : (n+1)*n ≤ (n+1)^2 := by nlinarith
    exact Nat.mul_le_mul ha (by omega)
  unfold extraClock
  nlinarith only [h0,h1,h2,h3,h4]

theorem extra_clock_budget (n L : ℕ) (delta : ℝ)
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta ≤ 1)
    (hL : (L:ℝ) ≤ logBudget ((n:ℝ)/delta)) :
    (extraClock n L:ℝ) ≤ 6000000*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := by
  let G:=logBudget ((n:ℝ)/delta)
  have hG : (1:ℝ) ≤ G := (by norm_num : (1:ℝ)≤7).trans (logBudget_ge_seven n delta hn hd hu)
  have hG12 : G ≤ G^12 := by simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 12)
  have hN : (1:ℝ) ≤ (n:ℝ)+1 := by
    nlinarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
  have hN23 : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3 := pow_le_pow_right₀ hN (by decide)
  have hLG : (L:ℝ)+1 ≤ 2*G := by dsimp only [G] at *;linarith only [hL,hG]
  have hCoarse : (extraClock n L:ℝ) ≤ 3000000*((n:ℝ)+1)^2*((L:ℝ)+1) := by
    exact_mod_cast extra_clock_polynomial n L
  have hLift : ((n:ℝ)+1)^2*((L:ℝ)+1) ≤ 2*((n:ℝ)+1)^3*G^12 := by
    calc
      _ ≤ ((n:ℝ)+1)^2*(2*G) := mul_le_mul_of_nonneg_left hLG (sq_nonneg _)
      _ ≤ ((n:ℝ)+1)^3*(2*G^12) := mul_le_mul hN23
        (mul_le_mul_of_nonneg_left hG12 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  nlinarith only [hCoarse,hLift]

theorem combined_first_selection_clock (K : ℝ) (n L a ticks : ℕ) (delta : ℝ)
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta ≤ 1)
    (hL : (L:ℝ) ≤ logBudget ((n:ℝ)/delta))
    (ha : (a:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12)
    (ht : ticks ≤ a+extraClock n L) :
    (ticks:ℝ) ≤ (K+mainLogCoefficient 6000000 12)*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  have he:=(extra_clock_budget n L delta hn hd hu hL).trans
    (cubic_log_conversion 6000000 12 n delta (by norm_num) hn hd hu)
  have htR : (ticks:ℝ) ≤ (a:ℝ)+(extraClock n L:ℝ) := by exact_mod_cast ht
  nlinarith only [ha,he,htR]

end NLARootLiteralFirstSelection
end
