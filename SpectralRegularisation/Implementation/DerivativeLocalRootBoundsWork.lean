module

public import SpectralRegularisation.Implementation.DerivativeLocalSeriesBoundsWork
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-! AI local coefficient majorants for products with small reciprocal roots.
No polynomial root list is executed; these are quantified algebraic bounds. -/
noncomputable section
namespace NLADerivativeLocalRootBounds
open scoped BigOperators
open PowerSeries NLADerivativeLocalSeriesBounds

theorem coeff_norm_linear_le (a : ℂ) (δ : ℝ) (ha : ‖a‖ ≤ δ) (n : ℕ) :
    ‖coeff n (1-C a*X)‖ ≤ coeff n (1+C δ*X) := by
  by_cases hn0 : n=0
  · subst n; simp
  by_cases hn1 : n=1
  · subst n; simpa using ha
  · simp [map_sub, map_add, coeff_one, coeff_C_mul, coeff_X, hn0, hn1]

theorem coeff_scaled_binomial (δ : ℝ) (d n : ℕ) :
    coeff n ((1+C δ*X : PowerSeries ℝ)^d)=(d.choose n : ℝ)*δ^n := by
  have hcoe : coeff n ((1+X : PowerSeries ℝ)^d)=(d.choose n : ℝ) := by
    have h : coeff n ((((1+Polynomial.X)^d : Polynomial ℝ)) : PowerSeries ℝ)=(d.choose n : ℝ) := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    simpa using h
  have hscale : rescale δ ((1+X : PowerSeries ℝ)^d)=(1+C δ*X)^d := by
    simp [rescale_X]
  rw [← hscale, coeff_rescale, hcoe, mul_comm]

theorem coeff_norm_small_root_product_le {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (δ : ℝ) (ha : ∀ i ∈ S, ‖a i‖ ≤ δ) (n : ℕ) :
    ‖coeff n (∏ i ∈ S, (1-C (a i)*X))‖ ≤ (S.card.choose n : ℝ)*δ^n := by
  classical
  have h : ∀ n, ‖coeff n (∏ i ∈ S, (1-C (a i)*X))‖ ≤
      coeff n ((1+C δ*X : PowerSeries ℝ)^S.card) := by
    intro n
    induction S using Finset.induction_on generalizing n with
    | empty =>
      by_cases hn : n=0 <;> simp [hn]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact coeff_norm_mul_le _ _ _ _ (coeff_norm_linear_le (a i) δ (ha i (Finset.mem_insert_self _ _)))
        (fun k => ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) k) n
  exact (h n).trans_eq (coeff_scaled_binomial δ S.card n)

end NLADerivativeLocalRootBounds
end
