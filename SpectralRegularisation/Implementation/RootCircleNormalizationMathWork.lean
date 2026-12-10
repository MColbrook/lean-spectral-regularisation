module

public import SpectralRegularisation.Implementation.GeometricCoefficientScalePolynomialWork

@[expose] public section

/-! Forward balanced-circle normalization, with exact degree and root gap.
The polynomial is the Taylor translation followed by the actual generic
geometric coefficient scaler. Physical caller composition is separate.
Attribution: Mathlib's pinned Taylor leading-coefficient/natural-degree and
evaluation identities, and the checked geometric-scaling coefficient theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCircleNormalizationMath
open Polynomial NLAGeometricCoefficientScalePolynomial

def normalizedCircle (m : ℕ) (centre : ℂ) (radius : ℝ) (p : ℂ[X]) : ℂ[X] :=
  scaledPolynomial ((radius⁻¹)^m) radius (taylor centre p)

theorem normalizedCircle_coeff (m : ℕ) (centre : ℂ) (radius : ℝ) (p : ℂ[X]) (j : ℕ) :
    (normalizedCircle m centre radius p).coeff j=
      (taylor centre p).coeff j*((radius⁻¹)^m*radius^j:ℝ) := by
  exact scaledPolynomial_coeff _ _ _ _

theorem normalizedCircle_monic_degree (m : ℕ) (centre : ℂ) (radius : ℝ) (hr : radius≠0)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m) :
    (normalizedCircle m centre radius p).Monic ∧ (normalizedCircle m centre radius p).natDegree=m := by
  let q:=normalizedCircle m centre radius p
  have hSource : (taylor centre p).coeff m=1 := by
    rw [←hDegree,coeff_taylor_natDegree]
    exact hMonic
  have hOne : (radius⁻¹)^m*radius^m=(1:ℝ) := by
    rw [←mul_pow,inv_mul_cancel₀ hr,one_pow]
  have hCoeff : q.coeff m=1 := by
    change (normalizedCircle m centre radius p).coeff m=1
    rw [normalizedCircle_coeff,hSource,hOne]
    simp
  have hBound : q.natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [show q=normalizedCircle m centre radius p from rfl,normalizedCircle_coeff]
    have hz : (taylor centre p).coeff j=0 := coeff_eq_zero_of_natDegree_lt
      (by simpa only [natDegree_taylor,hDegree] using hj)
    rw [hz,zero_mul]
  have hExact : q.natDegree=m := natDegree_eq_of_le_of_coeff_ne_zero hBound (by rw [hCoeff];exact one_ne_zero)
  refine ⟨?_,hExact⟩
  change q.coeff q.natDegree=1
  rw [hExact]
  exact hCoeff

theorem normalizedCircle_eval (m : ℕ) (centre : ℂ) (radius : ℝ) (p : ℂ[X]) (z : ℂ) :
    (normalizedCircle m centre radius p).eval z=
      (((radius⁻¹)^m:ℝ):ℂ)*p.eval (centre+(radius:ℂ)*z) := by
  simp [normalizedCircle,scaledPolynomial,taylor_eval,add_comm]

theorem normalizedCircle_root_iff (m : ℕ) (centre : ℂ) (radius : ℝ) (hr : radius≠0)
    (p : ℂ[X]) (z : ℂ) :
    (normalizedCircle m centre radius p).IsRoot z ↔ p.IsRoot (centre+(radius:ℂ)*z) := by
  have hMultiplier : (((radius⁻¹)^m:ℝ):ℂ)≠0 := by
    exact_mod_cast (pow_ne_zero m (inv_ne_zero hr))
  simp only [IsRoot,normalizedCircle_eval,mul_eq_zero,hMultiplier,false_or]

theorem normalizedCircle_gap (m : ℕ) (centre : ℂ) (radius sigma : ℝ) (hr : 0 < radius)
    (p : ℂ[X])
    (hGap : ∀ w : ℂ,p.IsRoot w → ‖w-centre‖ ≤ (1-sigma)*radius ∨ (1+sigma)*radius ≤ ‖w-centre‖) :
    ∀ z : ℂ,(normalizedCircle m centre radius p).IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖ := by
  intro z hz
  have hRoot := (normalizedCircle_root_iff m centre radius hr.ne' p z).mp hz
  have hDifference : centre+(radius:ℂ)*z-centre=(radius:ℂ)*z := by ring
  have hNorm : ‖centre+(radius:ℂ)*z-centre‖=radius*‖z‖ := by
    rw [hDifference,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have h:=hGap _ hRoot
  rw [hNorm] at h
  rcases h with h|h
  · left;nlinarith
  · right;nlinarith

end NLARootCircleNormalizationMath
end
