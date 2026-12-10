module

public import SpectralRegularisation.Implementation.RootSeedPairNormalizationWork

@[expose] public section

/-! Exact field formulas connecting stored pair-normalizer values to both
sides of the similarity. The positive branch proves all division guards;
the zero branch must separately choose the identity. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairRuntimeBridge
open Matrix NLARootSeedPairAlgebra NLARootSeedPairNormalization
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem right_as_scaled_left_adjoint (a b : ℂ) (s : ℝ)
    (hs : s≠0) (hE : energy a b≠0) :
    right a b s=(s^2/energy a b:ℝ) • (left a b s)ᴴ := by
  simp only [right,left,Matrix.conjTranspose_smul,star_trivial,
    coefficient_conjTranspose,smul_smul]
  congr 1
  field_simp [hs,hE] <;> ring

theorem normalized_square_ratio (c upper q : ℝ) (hc : c≠0) (hq : q≠0) :
    (c*upper)^2/(c^2*q)=upper^2/q := by
  field_simp [hc,hq] <;> ring

theorem runtime_right_formula (a b : ℂ) (c upper q : ℝ)
    (hc : c≠0) (hu : upper≠0) (hq : q≠0) (hE : energy a b=c^2*q) :
    right a b (c*upper)=(upper^2/q:ℝ) • (left a b (c*upper))ᴴ := by
  have he : energy a b≠0 := by rw [hE]; exact mul_ne_zero (pow_ne_zero 2 hc) hq
  rw [right_as_scaled_left_adjoint a b (c*upper) (mul_ne_zero hc hu) he,
    hE,normalized_square_ratio c upper q hc hq]

end NLARootSeedPairRuntimeBridge
end
