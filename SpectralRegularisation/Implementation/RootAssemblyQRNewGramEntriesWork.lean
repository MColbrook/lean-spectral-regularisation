module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open ContinuousLinearMap
open scoped InnerProduct
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem new_gram_entries {k:ℕ} (Q:EuclideanSpace ℂ (Fin k) →L[ℂ] V) (q:V) {ε:ℝ}
    (overlap:‖(Q†) q‖≤ε) (unit:|‖q‖^2-1|≤ε) :
    (∀ i:Fin k,‖inner ℂ (Q (EuclideanSpace.basisFun (Fin k) ℂ i)) q‖≤ε) ∧
      ‖inner ℂ q q-1‖≤ε:=by
  constructor
  · intro i
    rw [←Q.adjoint_inner_right,EuclideanSpace.basisFun_inner]
    exact (PiLp.norm_apply_le ((Q†) q) i).trans overlap
  · have self:inner ℂ q q=(‖q‖^2:ℝ):=by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have diag:inner ℂ q q-1=((‖q‖^2-1:ℝ):ℂ):=by rw [self];push_cast;rfl
    rw [diag,Complex.norm_real,Real.norm_eq_abs]
    exact unit
end NLARootMixedQR
end
