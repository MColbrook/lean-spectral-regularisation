module

public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedScaleDistanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.MixedQRGeometry
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The approximate subtraction residual remains nonzero. The scalar budget
is separated so that dyadic precision arithmetic can be reused independently. -/
theorem residual_lower_bound (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ)
    (scale : Fin n → ℝ) (j : Fin n)
    (biorthogonal : ∀ i k, dual i (x k) = if i = k then 1 else 0)
    (positive : ∀ i, 0 < scale i)
    (descending : ∀ i, i < j → scale j ≤ scale i)
    (dual_bound : ∀ i, ‖dual i‖ ≤ scale i)
    (column_error : ∀ i, i < j → ‖x' i - x i‖ ≤ 1 / (scale i)^8)
    (budget : (n : ℝ) / (scale j)^7 + 1 / (scale j)^17 ≤ 1/5)
    (v residual : E) (hv : v ∈ Submodule.span ℂ (x' '' {i : Fin n | i < j}))
    (rounding : ‖residual - (x j - v)‖ ≤ 1 / (scale j)^18) :
    (4/5 : ℝ) / scale j ≤ ‖residual‖ := by
  have distance := (scale_span_distance x x' dual scale j biorthogonal positive descending
    (fun i _ => dual_bound i) column_error).2 v hv
  have dj : dual j (x j) = 1 := by simp [biorthogonal]
  have dpositive : 0 < ‖dual j‖ := by
    apply norm_pos_iff.mpr
    intro zero
    rw [zero] at dj
    simpa using dj
  have numerator : 0 ≤ 1 - (n : ℝ) / (scale j)^7 := by
    have : 0 ≤ 1 / (scale j)^17 := one_div_nonneg.mpr (pow_nonneg (positive j).le 17)
    linarith
  have replace_dual : (1 - (n : ℝ) / (scale j)^7) / scale j ≤
      (1 - (n : ℝ) / (scale j)^7) / ‖dual j‖ := by
    exact div_le_div_of_nonneg_left numerator dpositive (dual_bound j)
  have lower := replace_dual.trans distance
  have reverse : ‖x j - v‖ - ‖residual‖ ≤ ‖residual - (x j - v)‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le (x j - v) residual
  have scalar : (4/5 : ℝ) / scale j + 1 / (scale j)^18 ≤
      (1 - (n : ℝ) / (scale j)^7) / scale j := by
    apply (le_div_iff₀ (positive j)).mpr
    have inverse : (1 / (scale j)^18) * scale j = 1 / (scale j)^17 := by field_simp <;> ring
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (positive j)), inverse]
    linarith
  linarith

end NLARootBatch.MixedQRGeometry
end
