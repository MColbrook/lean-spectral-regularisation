module

public import SpectralRegularisation.Implementation.RootSeedCoefficientBoundsWork

@[expose] public section

/-! A concrete logarithmic-size inverse cap for the seed coefficient solve.
The coefficient matrix here remains the explicitly named candidate; the
adjugate polynomial identity is not assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientInverse
open DeterministicSpectralRegularisation NLARootSeedCoefficientMatrix
open NLARootSeedCoefficientBounds NLARootSeedKrylovBounds NLARootSeedKrylov
open NLARootSeedClipping
open scoped Matrix.Norms.L2Operator

def coefficientScale (n : ℕ) : ℝ := ((n:ℝ)+1)*(6:ℝ)^n

theorem one_le_coefficientScale (n : ℕ) : 1 ≤ coefficientScale n := by
  have hp : 1 ≤ (6:ℝ)^n := one_le_pow₀ (by norm_num)
  dsimp [coefficientScale]
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem dimension_le_coefficientScale (n : ℕ) : (n:ℝ) ≤ coefficientScale n := by
  have hp : 1 ≤ (6:ℝ)^n := one_le_pow₀ (by norm_num)
  dsimp [coefficientScale]
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem six_pow_le_coefficientScale (n : ℕ) : (6:ℝ)^n ≤ coefficientScale n := by
  dsimp [coefficientScale]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 6) n,
    show (0:ℝ) ≤ (n:ℝ)*(6:ℝ)^n by positivity]

theorem candidate_norm_le_scale_cube {n : ℕ} (H : CMatrix n) (hH : ‖H‖ ≤ 2) :
    ‖candidateCoefficientMatrix H‖ ≤ (coefficientScale n)^3 := by
  calc
    _ ≤ (n:ℝ)^2*(6:ℝ)^n := candidateCoefficientMatrix_norm_le_six_pow H hH
    _ ≤ (coefficientScale n)^2*(coefficientScale n) := by
      gcongr
      · exact dimension_le_coefficientScale n
      · exact six_pow_le_coefficientScale n
    _ = _ := by ring

theorem clipped_candidate_inverse_norm_le {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99) (eta : ℝ)
    (heta : 0<eta) (hSmall : eta ≤ 1/128) :
    ‖(candidateCoefficientMatrix (clippedH H eta))⁻¹‖ ≤
      (coefficientScale n)^(4*n)/eta^(n*(n-1)/2) := by
  apply inverse_norm_le _ (coefficientScale n) (eta^(n*(n-1)/2))
    (one_le_coefficientScale n) (dimension_le_coefficientScale n)
  · exact candidate_norm_le_scale_cube _
      (le_of_lt (clippedH_norm_lt_two H eta (le_of_lt heta) hSmall hNorm))
  · exact pow_pos heta _
  · exact clipped_candidate_det_norm_lower H hH eta (le_of_lt heta)

end NLARootSeedCoefficientInverse
end
