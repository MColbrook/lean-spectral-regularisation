module

public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedSpanDistanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.MixedQRGeometry
open scoped BigOperators
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem prior_error_sum_bound (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ)
    (scale : Fin n → ℝ) (j : Fin n)
    (positive : ∀ i, 0 < scale i)
    (descending : ∀ i, i < j → scale j ≤ scale i)
    (dual_bound : ∀ i, i < j → ‖dual i‖ ≤ scale i)
    (column_error : ∀ i, i < j → ‖x' i - x i‖ ≤ 1 / (scale i)^8) :
    errorSum x x' dual j ≤ (n : ℝ) / (scale j)^7 := by
  classical
  let I := Finset.univ.filter (fun i : Fin n => i < j)
  have one (i : Fin n) (hi : i ∈ I) : ‖dual i‖ * ‖x' i - x i‖ ≤ 1 / (scale j)^7 := by
    have ij : i < j := (Finset.mem_filter.mp hi).2
    calc
      _ ≤ scale i * (1 / (scale i)^8) :=
        mul_le_mul (dual_bound i ij) (column_error i ij) (norm_nonneg _) (positive i).le
      _ = 1 / (scale i)^7 := by field_simp <;> ring
      _ ≤ 1 / (scale j)^7 := one_div_le_one_div_of_le (pow_pos (positive j) 7)
        (pow_le_pow_left₀ (positive j).le (descending i ij) 7)
  calc
    _ ≤ ∑ i ∈ I, 1 / (scale j)^7 := Finset.sum_le_sum one
    _ = (I.card : ℝ) * (1 / (scale j)^7) := by simp
    _ ≤ (n : ℝ) * (1 / (scale j)^7) := by
      apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr (pow_nonneg (positive j).le 7))
      exact_mod_cast (show I.card ≤ n by simpa using I.card_le_univ)
    _ = _ := by ring

/-- The perturbation and pointwise distance bounds in the mixed QR induction. -/
theorem scale_span_distance (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ)
    (scale : Fin n → ℝ) (j : Fin n)
    (biorthogonal : ∀ i k, dual i (x k) = if i = k then 1 else 0)
    (positive : ∀ i, 0 < scale i)
    (descending : ∀ i, i < j → scale j ≤ scale i)
    (dual_bound : ∀ i, i < j → ‖dual i‖ ≤ scale i)
    (column_error : ∀ i, i < j → ‖x' i - x i‖ ≤ 1 / (scale i)^8) :
    ‖transport x x' dual j - ContinuousLinearMap.id ℂ E‖ ≤ (n : ℝ) / (scale j)^7 ∧
    ∀ v ∈ Submodule.span ℂ (x' '' {i : Fin n | i < j}),
      (1 - (n : ℝ) / (scale j)^7) / ‖dual j‖ ≤ ‖x j - v‖ := by
  have bound := prior_error_sum_bound x x' dual scale j positive descending dual_bound column_error
  refine ⟨(transport_norm x x' dual j).trans bound, ?_⟩
  intro v hv
  exact (div_le_div_of_nonneg_right (sub_le_sub_left bound 1) (norm_nonneg _)).trans
    (span_distance x x' dual j biorthogonal v hv)

end NLARootBatch.MixedQRGeometry
end
