module

public import SpectralRegularisation.Implementation.FastWeightedPhaseRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseAnalytic
open Polynomial Complex Set Metric NLAWeightedPhaseTrials NLAExponentialWeightApproximation

theorem circle_sup_bounds (P : Polynomial ℂ) :
    0 ≤ sSup ((fun z : ℂ=>‖P.eval z‖) '' sphere 0 1) ∧
      ∀ z : ℂ, ‖z‖=1 → ‖P.eval z‖ ≤ sSup ((fun w : ℂ=>‖P.eval w‖) '' sphere 0 1) := by
  obtain ⟨z,hz,hmax⟩:=NLACirclePhaseSampling.exists_polynomial_circle_max P 1 (by norm_num)
  have hb : BddAbove ((fun w : ℂ=>‖P.eval w‖) '' sphere 0 1) := by
    refine ⟨‖P.eval z‖,?_⟩
    rintro x ⟨w,hw,rfl⟩
    exact hmax w (by simpa using hw)
  have hbound : ∀ w : ℂ, ‖w‖=1 → ‖P.eval w‖ ≤
      sSup ((fun v : ℂ=>‖P.eval v‖) '' sphere 0 1) := by
    intro w hw
    exact le_csSup hb ⟨w,by simpa using hw,rfl⟩
  exact ⟨(norm_nonneg _).trans (hbound z hz),hbound⟩

theorem all_trials_true_objective (n J A j : ℕ) (hn : 2≤n) (hJ : 0<J) (hj : j≤2*n)
    (g : Polynomial ℂ) (c c0 z0 : ℂ) (hz0 : ‖z0‖=1)
    (hBudget : 1+|c0.re|+|c0.im| ≤ (A:ℝ)) (hClose : ‖c0-c‖ ≤ 1/100)
    (hDegree : (g*weightPolynomial c0 (64*A)).natDegree ≤ J)
    (hNear : (49/50:ℝ)*sSup ((fun z : ℂ=>‖(g*weightPolynomial c0 (64*A)).eval z‖) '' sphere 0 1) ≤
      ‖(g*weightPolynomial c0 (64*A)).eval z0‖) :
    (1 ≤ ‖NLAPhaseTrialResult.trialValue z0 (weightedDenominator n J) j‖ ∧
      ‖NLAPhaseTrialResult.trialValue z0 (weightedDenominator n J) j‖ ≤ 1+1/(500*(J:ℝ))) ∧
      ∀ w : ℂ, ‖w‖=1 → (9/10:ℝ)*‖g.eval w*Complex.exp ((-c)*w)‖ ≤
        ‖g.eval (NLAPhaseTrialResult.trialValue z0 (weightedDenominator n J) j)*
          Complex.exp ((-c)*NLAPhaseTrialResult.trialValue z0 (weightedDenominator n J) j)‖ := by
  have heq : NLAPhaseTrialResult.trialValue z0 (weightedDenominator n J) j=weightedTrial n J z0 j := rfl
  rw [heq]
  obtain ⟨hA,hc0⟩:=coordinate_budget_bounds A c0 hBudget
  obtain ⟨hsup,hCircle⟩:=circle_sup_bounds (g*weightPolynomial c0 (64*A))
  have hRetain:=all_trials_retain n J hn hJ (g*weightPolynomial c0 (64*A)) hDegree _ hsup hCircle z0 hz0 hNear j hj
  have hNorm:= (trial_norm_and_distance n J j hn hJ z0 hz0).1
  obtain ⟨hOff,hOffUp⟩:=trial_offset_bounds n J j hn hJ hj
  have hNormLow : 1≤‖weightedTrial n J z0 j‖ := by rw [hNorm];linarith
  have hNormUp : ‖weightedTrial n J z0 j‖≤1+1/(500*(J:ℝ)) := by rw [hNorm];linarith
  have hSmall : 1/(500*(J:ℝ))≤1 := by
    have hJR : (1:ℝ)≤J := by exact_mod_cast (show 1≤J by omega)
    apply (div_le_one (by positivity : 0<500*(J:ℝ))).2
    linarith
  refine ⟨⟨hNormLow,hNormUp⟩,?_⟩
  intro w hw
  apply weighted_retention_of_polynomial_retention g A hA c c0 (weightedTrial n J z0 j) w hc0 hClose
    (by linarith) (by rw [hw];norm_num)
  exact (mul_le_mul_of_nonneg_left (hCircle w hw) (by norm_num : (0:ℝ)≤977/1000)).trans hRetain

end NLAFastWeightedPhaseAnalytic
