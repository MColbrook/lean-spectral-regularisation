module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! AI development of the local coefficient estimate in manuscript534-553.
Formal geometric products are actual power series, not supplied inverse tables.
The polynomial quotient/derivative identification is a separate next bridge.
Uses pinned Mathlib PowerSeries.rescale and mk_one_pow_eq_mk_choose_add. -/
noncomputable section
namespace NLADerivativeLocalSeriesBounds
open scoped BigOperators
open PowerSeries

noncomputable def geometric (a : ℂ) : PowerSeries ℂ := rescale a (mk 1)

theorem coeff_geometric (a : ℂ) (n : ℕ) : coeff n (geometric a)=a^n := by
  simp [geometric, coeff_rescale]

theorem geometric_mul_linear (a : ℂ) :
    geometric a * (1-C a*X)=1 := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one ℂ)
  simpa [geometric] using h

theorem coeff_norm_geometric_le (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖coeff n (geometric a)‖ ≤ coeff n (mk 1 : PowerSeries ℝ) := by
  simpa [coeff_geometric, norm_pow] using (pow_le_one₀ (norm_nonneg a) ha : ‖a‖^n ≤ 1)

theorem coeff_norm_mul_le (f g : PowerSeries ℂ) (F G : PowerSeries ℝ)
    (hf : ∀ n, ‖coeff n f‖ ≤ coeff n F) (hg : ∀ n, ‖coeff n g‖ ≤ coeff n G) (n : ℕ) :
    ‖coeff n (f*g)‖ ≤ coeff n (F*G) := by
  rw [coeff_mul, coeff_mul]
  calc
    ‖∑ p ∈ Finset.antidiagonal n, coeff p.1 f*coeff p.2 g‖
        ≤ ∑ p ∈ Finset.antidiagonal n, ‖coeff p.1 f*coeff p.2 g‖ := norm_sum_le _ _
    _ = ∑ p ∈ Finset.antidiagonal n, ‖coeff p.1 f‖*‖coeff p.2 g‖ := by simp only [norm_mul]
    _ ≤ ∑ p ∈ Finset.antidiagonal n, coeff p.1 F*coeff p.2 G := by
      exact Finset.sum_le_sum fun p hp => mul_le_mul (hf p.1) (hg p.2)
        (norm_nonneg _) ((norm_nonneg _).trans (hf p.1))

theorem coeff_norm_prod_geometric_le {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (n : ℕ) :
    ‖coeff n (∏ i ∈ s, geometric (a i))‖ ≤ coeff n ((mk 1 : PowerSeries ℝ)^s.card) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    by_cases hn : n=0 <;> simp [hn]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact coeff_norm_mul_le _ _ _ _ (coeff_norm_geometric_le (a i) (ha i (Finset.mem_insert_self _ _)))
      (fun k => ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) k) n

theorem coeff_norm_inverse_product_le_choose (l : ℕ) (a : Fin (l+1) → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (r : ℕ) :
    ‖coeff r (∏ i, geometric (a i))‖ ≤ ((l+r).choose l : ℝ) := by
  have h := coeff_norm_prod_geometric_le (Finset.univ : Finset (Fin (l+1))) a (fun i hi => ha i) r
  simpa only [Finset.card_univ, Fintype.card_fin,
    mk_one_pow_eq_mk_choose_add, coeff_mk] using h


theorem prod_geometric_mul_linear {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, geometric (a i)) * (∏ i ∈ s, (1-C (a i)*X))=1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_mul_mul_comm,
      geometric_mul_linear, ih, one_mul]

theorem prod_geometric_eq_actual_inverse {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    (∏ i ∈ s, geometric (a i)) = (∏ i ∈ s, (1-C (a i)*X))⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2
  exact prod_geometric_mul_linear s a

theorem coeff_norm_actual_inverse_le_choose (l : ℕ) (a : Fin (l+1) → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (r : ℕ) :
    ‖coeff r ((∏ i, (1-C (a i)*X))⁻¹)‖ ≤ ((l+r).choose l : ℝ) := by
  rw [← prod_geometric_eq_actual_inverse]
  exact coeff_norm_inverse_product_le_choose l a ha r

end NLADerivativeLocalSeriesBounds
end
