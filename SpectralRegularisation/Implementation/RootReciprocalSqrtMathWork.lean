module

public import SpectralRegularisation

@[expose] public section

/-! Algebra for reciprocal square-root Newton refinement.
No square root is evaluated by the real-field RAM. These are error identities
and inequalities; the separately counted program will realize the iteration. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt

def reciprocalStep (x y : ℝ) : ℝ := y*(3-x*y^2)/2
def residual (x y : ℝ) : ℝ := 1-x*y^2

theorem step_residual_identity (x y : ℝ) :
    residual x (reciprocalStep x y)
      = (residual x y)^2*(3+residual x y)/4 := by
  unfold residual reciprocalStep
  ring

theorem step_positive (x y : ℝ) (hy : 0 < y) (he : 0 ≤ residual x y) :
    0 < reciprocalStep x y := by
  have hf : 0 < 3-x*y^2 := by unfold residual at he; linarith
  exact div_pos (mul_pos hy hf) (by norm_num)

theorem step_residual_bounds (x y : ℝ) (he : 0 ≤ residual x y)
    (hu : residual x y ≤ 1) :
    0 ≤ residual x (reciprocalStep x y) ∧
      residual x (reciprocalStep x y) ≤ (residual x y)^2 := by
  rw [step_residual_identity]
  constructor
  · positivity
  · have hmul := mul_le_mul_of_nonneg_left (by linarith : 3+residual x y ≤ 4)
      (sq_nonneg (residual x y))
    nlinarith

theorem calibrated_residual (x d : ℝ) (hd : 0 < d)
    (hupper : x ≤ d^2) (hlower : d^2 ≤ 4*x) :
    0 ≤ residual x d⁻¹ ∧ residual x d⁻¹ ≤ 3/4 := by
  have hne : d ≠ 0 := ne_of_gt hd
  have hsq : 0 < d^2 := sq_pos_of_pos hd
  have heq : residual x d⁻¹ = (d^2-x)/d^2 := by
    unfold residual
    field_simp
    <;> ring
  rw [heq]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hupper) hsq.le
  · apply (div_le_iff₀ hsq).2
    nlinarith

end NLARootReciprocalSqrt
end
