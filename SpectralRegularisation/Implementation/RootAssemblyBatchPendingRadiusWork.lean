module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open DeterministicSpectralRegularisation NLARootLocalStagePotential

/-- The true ceil n^(25/144) cap is at most the integer square root at accelerated orders. -/
theorem paperK_square_bound (n : ℕ) (big : 2^20≤n) : paperK n ^ 2≤n := by
  let s := Nat.sqrt n
  have pair : 2≤s := Nat.le_sqrt'.2 (by omega)
  have room : n<(s+1)^2 := Nat.lt_succ_sqrt' n
  have scale : s+1≤s^2 := by nlinarith [Nat.mul_le_mul_right s pair]
  have n4 : n≤s^4 := by
    have h := Nat.pow_le_pow_left scale 2
    nlinarith only [h,room]
  have goal : n^25≤s^144 := by
    calc
      n^25≤(s^4)^25 := Nat.pow_le_pow_left n4 _
      _=s^100 := by rw [←pow_mul]
      _≤s^144 := Nat.pow_le_pow_right (by omega) (by decide)
  have cap : paperK n≤s := NLARootPhaseParameters.phaseK_least n (by omega) s goal
  exact (Nat.pow_le_pow_left cap 2).trans (Nat.sqrt_le' n)

theorem total_pending_radius (p : Parameters) (acc : accelerated p) {q : ℕ} (size : q≤paperK p.n) :
    (q:ℝ)*p.radius≤p.delta/(2:ℝ)^20 := by
  have rank : q^2≤p.n := (Nat.pow_le_pow_left size 2).trans (paperK_square_bound p.n acc.2)
  have qr : (q:ℝ)^2≤p.n := by exact_mod_cast rank
  have positive : (0:ℝ)<p.n := by exact_mod_cast (show 0<p.n by have := p.order;omega)
  have lr : (1:ℝ)≤p.L := by exact_mod_cast p.level_positive
  obtain ⟨_,mn⟩ := paperM_bounds p
  have dim : (paperM p.n p.depth:ℝ)≤p.n := by exact_mod_cast mn
  have base := (le_div_iff₀ (by positivity : (0:ℝ)<2^40*(p.n:ℝ)^2*(p.L:ℝ))).mp p.radius_feasible
  have upper := mul_le_mul_of_nonneg_left dim (sq_nonneg p.delta)
  have shrink := mul_le_mul_of_nonneg_left lr (by positivity : 0≤p.radius^2*((2:ℝ)^40*(p.n:ℝ)^2))
  have smaller : p.radius^2*((2:ℝ)^40*(p.n:ℝ))≤p.delta^2 := by
    apply (mul_le_mul_iff_left₀ positive).mp
    nlinarith only [base,upper,shrink]
  have final := mul_le_mul_of_nonneg_right qr (sq_nonneg p.radius)
  have square : ((q:ℝ)*p.radius)^2≤(p.delta/(2:ℝ)^20)^2 := by
    norm_num at smaller ⊢
    nlinarith only [final,smaller]
  exact (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg q) p.radius_positive.le) (div_nonneg p.delta_positive.le (by norm_num))).mp square
end NLARootBatch.PricedIteration
end
