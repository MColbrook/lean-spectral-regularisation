module

public import SpectralRegularisation.Implementation.RootCircleNormalizationMathWork
public import SpectralRegularisation.Implementation.FactorAffineIdentityWork

@[expose] public section

/-! Exact physical-forward interpretation for backward and cluster factors. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryBackIdentity
open Polynomial NLAFactorCoefficientGeometry NLAFactorAffineIdentity
  NLARootCircleNormalizationMath

theorem normalizedBack_eq_affineBack (k : ℕ) (c : ℂ) (r : ℝ) (hr : r≠0)
    (p : ℂ[X]) (hp : p.natDegree ≤ k) :
    normalizedCircle k (-c*(r⁻¹:ℝ)) r⁻¹ p=affineBack k c (r:ℂ) p := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr
  rw [affineBack_eq_scaled_comp k c (r:ℂ) hrC p hp]
  apply Polynomial.funext
  intro z
  rw [normalizedCircle_eval]
  simp only [inv_inv,Complex.ofReal_pow,Complex.ofReal_inv,eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  congr 1
  congr 1
  ring

theorem affineBack_monic_degree (k : ℕ) (c : ℂ) (r : ℝ) (hr : r≠0)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=k) :
    (affineBack k c (r:ℂ) p).Monic ∧ (affineBack k c (r:ℂ) p).natDegree=k := by
  rw [←normalizedBack_eq_affineBack k c r hr p (le_of_eq hd)]
  exact normalizedCircle_monic_degree k (-c*(r⁻¹:ℝ)) r⁻¹ (inv_ne_zero hr) p hp hd

theorem normalizedMonomial_cluster (k : ℕ) (c : ℂ) :
    normalizedCircle k (-c) 1 (X^k)=(X-C c)^k := by
  apply Polynomial.funext
  intro z
  rw [normalizedCircle_eval]
  simp [sub_eq_add_neg,add_comm]

end NLABalancedRecoveryBackIdentity
end
