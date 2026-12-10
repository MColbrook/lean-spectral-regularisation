module

public import SpectralRegularisation.Implementation.RootBatchTaxicabRatioWork

@[expose] public section

/-! Propagate the manuscript's relative 1/20 error in a stored squared norm
through the sharper, dimension-dependent perturbation of the vector. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch

theorem computed_norm_window {n : ℕ} (hn : 2 ≤ n) {x X : ℝ} (hx : 0 ≤ x)
    (err : |X-x| < (1/(100*(n:ℝ)^2))*x) :
    399*x/400 ≤ X ∧ X ≤ 401*x/400 := by
  have size : (2:ℝ) ≤ n := by exact_mod_cast hn
  have den : (0:ℝ) < 100*(n:ℝ)^2 := by positivity
  have rate : 1/(100*(n:ℝ)^2) ≤ 1/400 := (div_le_iff₀ den).mpr
    (by nlinarith only [size, sq_nonneg ((n:ℝ)-2)])
  obtain ⟨lo, hi⟩ := abs_lt.mp (err.trans_le (mul_le_mul_of_nonneg_right rate hx))
  constructor <;> linarith only [lo, hi]

theorem estimated_norm_quarter {n : ℕ} (hn : 2 ≤ n) {x X word : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X)
    (err : |X-x| < (1/(100*(n:ℝ)^2))*x)
    (lo : 19*X^2/20 ≤ word) (hi : word ≤ 21*X^2/20) :
    0 ≤ word ∧ 3*x/4 ≤ Real.sqrt word ∧ Real.sqrt word ≤ 5*x/4 := by
  obtain ⟨xl, xu⟩ := computed_norm_window hn hx err
  have wl : 0 ≤ word := (by positivity : 0 ≤ 19*X^2/20).trans lo
  have lower := (sq_le_sq₀ (by positivity : 0 ≤ 399*x/400) hX).mpr xl
  have upper := (sq_le_sq₀ hX (by positivity : 0 ≤ 401*x/400)).mpr xu
  refine ⟨wl, (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_,
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_⟩
  · rw [Real.sq_sqrt wl]
    nlinarith only [lower, lo, sq_nonneg x]
  · rw [Real.sq_sqrt wl]
    nlinarith only [upper, hi, sq_nonneg x]

end NLARootBatch
end
