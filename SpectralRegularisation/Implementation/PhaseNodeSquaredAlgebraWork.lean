module

public import SpectralRegularisation.Implementation.PhaseNodeTargetWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeSquaredAlgebra
open NLAPhaseNodeTarget NLAScalarNodeAvoidance

theorem squaredModulus_eq_norm_sq (z : ℂ) : squaredModulus z=‖z‖^2 := by
  simpa only [squaredModulus,Complex.normSq_apply] using Complex.normSq_eq_norm_sq z

theorem large_branch (a b : ℂ) (h : squaredModulus a<4*squaredModulus b) : ‖a‖/2<‖b‖ := by
  rw [squaredModulus_eq_norm_sq,squaredModulus_eq_norm_sq] at h
  nlinarith [norm_nonneg a,norm_nonneg b]

theorem small_branch (a b : ℂ) (h : ¬squaredModulus a<4*squaredModulus b) : ‖b‖≤‖a‖/2 := by
  rw [squaredModulus_eq_norm_sq,squaredModulus_eq_norm_sq] at h
  nlinarith [norm_nonneg a,norm_nonneg b]

def thresholdSquared (D : ℝ) (a : ℂ) : ℝ := squaredModulus a/(100*(D*D))

theorem threshold_squared (D : ℝ) (a : ℂ) : thresholdSquared D a=(trialThreshold D a)^2 := by
  rw [thresholdSquared,squaredModulus_eq_norm_sq]
  dsimp [trialThreshold]
  ring

theorem squared_failure_iff (D : ℝ) (hD : 0<D) (j : ℕ) (a b : ℂ) :
    squaredModulus (trialValue D j a b)<thresholdSquared D a ↔
      ‖trialValue D j a b‖<trialThreshold D a := by
  rw [squaredModulus_eq_norm_sq,threshold_squared]
  exact sq_lt_sq₀ (norm_nonneg _) (by dsimp [trialThreshold]; positivity)

end NLAPhaseNodeSquaredAlgebra
