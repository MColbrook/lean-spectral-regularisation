module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open ContinuousLinearMap
open scoped InnerProduct
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A small Gram defect controls the forward and adjoint operator norms and
makes the exact orthogonalization residual map a contraction, including
the initial empty-column case. -/
theorem adjoint_pass_bounds (Q:U →L[ℂ] V) {e:ℝ}
    (small:e≤1/16) (defect:‖(Q†) ∘L Q-ContinuousLinearMap.id ℂ U‖≤e) :
    ‖Q‖≤5/4 ∧ ‖(Q†)‖≤5/4 ∧ (∀ a:U,‖a-(Q†) (Q a)‖≤e*‖a‖) ∧
      ∀ x:V,‖x-Q ((Q†) x)‖≤‖x‖:=by
  let I:=ContinuousLinearMap.id ℂ U
  let G:=(Q†) ∘L Q
  have gi:‖G-I‖≤e:=defect
  have idn:‖I‖≤1:=ContinuousLinearMap.norm_id_le
  have gg:‖G‖≤e+1:=by
    have tri:=norm_add_le (G-I) I
    rw [sub_add_cancel] at tri
    linarith only [tri,gi,idn]
  have ident:‖G‖=‖Q‖*‖Q‖:=Q.norm_adjoint_comp_self
  have q:‖Q‖≤5/4:=by nlinarith only [gg,ident,small,norm_nonneg Q]
  have adj:‖(Q†)‖≤5/4:=by simpa only [LinearIsometryEquiv.norm_map] using q
  refine ⟨q,adj,?_,?_⟩
  · intro a
    rw [norm_sub_rev]
    change ‖(G-I) a‖≤e*‖a‖
    exact ((G-I).le_opNorm a).trans (mul_le_mul_of_nonneg_right gi (norm_nonneg a))
  · intro x
    let a:=(Q†) x
    have prod:‖Q a‖≤(5/4:ℝ)*‖a‖:=(Q.le_opNorm a).trans (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    have sqp:‖Q a‖^2≤((5/4:ℝ)*‖a‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr prod
    have eqn:‖x-Q a‖^2=‖x‖^2-2*‖a‖^2+‖Q a‖^2:=by
      rw [norm_sub_sq (𝕜:=ℂ),←Q.adjoint_inner_left a x]
      change _=_
      rw [inner_self_eq_norm_sq (𝕜:=ℂ)]
    change ‖x-Q a‖≤‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [eqn,sqp,sq_nonneg ‖a‖]
end NLARootMixedQR
end
