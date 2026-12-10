module

public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedResidualBoundWork
public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedScalarBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedQRGeometry
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The paper's dyadic precision, biorthogonality and prior column error
give the stated 0.8*2^(-b_j) residual bound after the approximate subtractions.
The actual two-pass program supplies `v`, `residual` and `rounding`. -/
theorem dyadic_residual_lower_bound (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ)
    (precision : Fin n → ℕ) (j : Fin n)
    (biorthogonal : ∀ i k, dual i (x k) = if i = k then 1 else 0)
    (descending : ∀ i, i < j → precision j ≤ precision i)
    (dual_bound : ∀ i, ‖dual i‖ ≤ ((2^(precision i) : ℕ) : ℝ))
    (column_error : ∀ i, i < j → ‖x' i - x i‖ ≤ 1 / (((2^(precision i) : ℕ) : ℝ))^8)
    (floor : Nat.clog 2 (2*n) ≤ precision j)
    (v residual : E) (hv : v ∈ Submodule.span ℂ (x' '' {i : Fin n | i < j}))
    (rounding : ‖residual - (x j - v)‖ ≤ 1 / (((2^(precision j) : ℕ) : ℝ))^18) :
    (4/5 : ℝ) / ((2^(precision j) : ℕ) : ℝ) ≤ ‖residual‖ := by
  apply residual_lower_bound x x' dual (fun i => ((2^(precision i) : ℕ) : ℝ)) j
    biorthogonal _ _ dual_bound column_error _ v residual hv rounding
  · intro i
    positivity
  · intro i hi
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (descending i hi))
  · exact dyadic_residual_scalar_budget n (precision j) (by have bound := j.isLt; omega) floor

end NLARootBatch.MixedQRGeometry
end
