module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open ContinuousLinearMap
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The recorded diagonal is the same positive scalar used to normalize
the residual. Multiplying the new column back recovers the actual residual. -/
theorem normalized_formulas (T:V →L[ℂ] U) (u:V) {d:ℝ} (pd:0<d) :
    let q:V:=((d:ℂ)⁻¹) • u
    (d:ℂ) • q=u ∧ ‖q‖=‖u‖/d ∧ ‖T q‖=‖T u‖/d:=by
  intro q
  have nd:(d:ℂ)≠0:=by exact_mod_cast pd.ne'
  have cn:‖(d:ℂ)‖=d:=by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pd]
  refine ⟨?_,?_,?_⟩
  · change (d:ℂ) • ((d:ℂ)⁻¹ • u)=u
    rw [smul_smul,mul_inv_cancel₀ nd,one_smul]
  · change ‖(d:ℂ)⁻¹ • u‖=_
    rw [norm_smul,norm_inv,cn,div_eq_mul_inv,mul_comm]
  · change ‖T ((d:ℂ)⁻¹ • u)‖=_
    rw [map_smul,norm_smul,norm_inv,cn,div_eq_mul_inv,mul_comm]
end NLARootMixedQR
end
