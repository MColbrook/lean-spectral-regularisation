module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open ContinuousLinearMap
open scoped InnerProduct
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The final QR Gram certificate and reconstruction error bound the
ordinary R column. This does not assume a separate small bound on a₁+a₂.
Reuse: mathlib's norm_adjoint_comp_self and operator-norm inequalities. -/
theorem qr_column_norm_bound (Q : U →L[ℂ] V) (r : U) (x : V)
    (gram : ‖(Q†) ∘L Q-ContinuousLinearMap.id ℂ U‖ ≤ 1/2)
    (source : ‖x‖ ≤ 1) (reconstruct : ‖Q r-x‖ ≤ 1/4) : ‖r‖ ≤ 4 := by
  let I := ContinuousLinearMap.id ℂ U
  let G := (Q†) ∘L Q
  have gi : ‖G-I‖ ≤ (1/2:ℝ) := gram
  have idn : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have gn : ‖G‖ ≤ 3/2 := by
    have triangle := norm_add_le (G-I) I
    rw [sub_add_cancel] at triangle
    linarith only [triangle,gi,idn]
  have square : ‖G‖ = ‖Q‖*‖Q‖ := Q.norm_adjoint_comp_self
  have qn : ‖Q‖ ≤ 3/2 := by nlinarith only [gn,square,norm_nonneg Q]
  have adj : ‖(Q†)‖ ≤ 3/2 := by simpa only [LinearIsometryEquiv.norm_map] using qn
  have error : ‖G r-r‖ ≤ (1/2:ℝ)*‖r‖ :=
    ((G-I).le_opNorm r).trans (mul_le_mul_of_nonneg_right gram (norm_nonneg _))
  have reverse : ‖r‖-‖G r‖ ≤ ‖G r-r‖ := by simpa only [norm_sub_rev] using norm_sub_norm_le r (G r)
  have image : ‖Q r‖ ≤ 5/4 := by
    have triangle := norm_add_le (Q r-x) x
    rw [sub_add_cancel] at triangle
    linarith only [triangle,source,reconstruct]
  have factor : ‖G r‖ ≤ (3/2:ℝ)*‖Q r‖ :=
    ((Q†).le_opNorm (Q r)).trans (mul_le_mul_of_nonneg_right adj (norm_nonneg _))
  linarith only [reverse,error,image,factor]

theorem dyadic_column_error_at_most_quarter (b : ℕ) (positive : 1 ≤ b) :
    1 / (((2^b : ℕ) : ℝ))^8 ≤ 1/4 := by
  have natTwo : 2 ≤ 2^b := by
    calc
      2 = 2^1 := by decide
      _ ≤ 2^b := Nat.pow_le_pow_right (by decide) positive
  have two : (2 : ℝ) ≤ ((2^b : ℕ) : ℝ) := by exact_mod_cast natTwo
  have power : (4 : ℝ) ≤ (((2^b : ℕ) : ℝ))^8 := by
    calc
      _ ≤ (2:ℝ)^8 := by norm_num
      _ ≤ (((2^b:ℕ):ℝ))^8 := pow_le_pow_left₀ (by norm_num) two 8
  exact one_div_le_one_div_of_le (by norm_num) power

end NLARootBatch.TriangularPreparation
end
