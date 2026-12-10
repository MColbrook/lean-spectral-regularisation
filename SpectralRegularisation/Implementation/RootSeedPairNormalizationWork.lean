module

public import SpectralRegularisation.Implementation.RootSeedPairAlgebraWork

@[expose] public section

/-! Rationally normalized two-coordinate seed elimination. All norm statements
use the Euclidean induced matrix norm. The scale is an ordinary real parameter;
an executed guarded-division and bisection program must compute it separately.
No square-root operation, supplied trace or accuracy oracle is assumed here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairNormalization
open Matrix NLARootSeedPairAlgebra
open scoped Matrix.Norms.L2Operator ComplexConjugate

def left (a b : ℂ) (s : ℝ) : PairMatrix := (s⁻¹:ℝ) • coefficient a b
def right (a b : ℂ) (s : ℝ) : PairMatrix := (s/energy a b:ℝ) • adjoint a b

theorem coefficient_mul_adjoint_real (a b : ℂ) :
    coefficient a b*adjoint a b = energy a b • (1:PairMatrix) := by
  rw [coefficient_mul_adjoint]
  rfl

theorem adjoint_mul_coefficient_real (a b : ℂ) :
    adjoint a b*coefficient a b = energy a b • (1:PairMatrix) := by
  rw [adjoint_mul_coefficient]
  rfl

theorem left_mul_right (a b : ℂ) (s : ℝ)
    (hs : s≠0) (hE : energy a b≠0) :
    left a b s*right a b s=1 := by
  simp only [left,right,smul_mul_smul,coefficient_mul_adjoint_real,smul_smul]
  have hc : s⁻¹*(s/energy a b)*energy a b=1 := by field_simp
  rw [hc,one_smul]

theorem right_mul_left (a b : ℂ) (s : ℝ)
    (hs : s≠0) (hE : energy a b≠0) :
    right a b s*left a b s=1 := by
  simp only [left,right,smul_mul_smul,adjoint_mul_coefficient_real,smul_smul]
  have hc : (s/energy a b)*s⁻¹*energy a b=1 := by field_simp
  rw [hc,one_smul]

theorem left_norm_squared (a b : ℂ) (s : ℝ) :
    ‖left a b s‖^2=energy a b/s^2 := by
  simp only [left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    coefficient_norm_squared,inv_pow,div_eq_mul_inv]
  ring

theorem right_norm_squared (a b : ℂ) (s : ℝ) (hE : energy a b≠0) :
    ‖right a b s‖^2=s^2/energy a b := by
  simp only [right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    adjoint_norm_squared,div_pow]
  field_simp

theorem left_norm_le_one (a b : ℂ) (s : ℝ)
    (hE : 0<energy a b) (hLower : energy a b≤s^2) :
    ‖left a b s‖≤1 := by
  have hs2 : 0<s^2 := lt_of_lt_of_le hE hLower
  have h := (div_le_one hs2).mpr hLower
  rw [← left_norm_squared] at h
  nlinarith

theorem right_norm_le_one_add (a b : ℂ) (s eps : ℝ)
    (hE : 0<energy a b) (heps : 0≤eps)
    (hUpper : s^2≤(1+eps)^2*energy a b) :
    ‖right a b s‖≤1+eps := by
  have h := (div_le_iff₀ hE).mpr hUpper
  rw [← right_norm_squared a b s (ne_of_gt hE)] at h
  nlinarith [norm_nonneg (right a b s)]

theorem rational_pair_elimination_bounds (a b : ℂ) (s eps : ℝ)
    (hs : s≠0) (hE : 0<energy a b) (heps : 0≤eps)
    (hLower : energy a b≤s^2) (hUpper : s^2≤(1+eps)^2*energy a b) :
    left a b s*right a b s=1 ∧ right a b s*left a b s=1 ∧
      ‖left a b s‖≤1 ∧ ‖right a b s‖≤1+eps := by
  exact ⟨left_mul_right a b s hs (ne_of_gt hE),
    right_mul_left a b s hs (ne_of_gt hE),left_norm_le_one a b s hE hLower,
    right_norm_le_one_add a b s eps hE heps hUpper⟩

end NLARootSeedPairNormalization
end
