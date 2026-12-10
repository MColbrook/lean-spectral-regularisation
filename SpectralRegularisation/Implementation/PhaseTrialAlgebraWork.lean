module

public import SpectralRegularisation.Implementation.PhaseTrialResultWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTrialAlgebra

theorem trial_with_multiplier (z a b : ℂ) (r D : ℝ) (j : ℕ) :
    NLAScalarNodeAvoidance.trialValue D j a (((r:ℂ)*z)*b)=
      a-((r:ℂ)*NLAPhaseTrialResult.trialValue z D j)*b := by
  simp only [NLAScalarNodeAvoidance.trialValue,NLAScalarNodeAvoidance.trialScale,
    NLAPhaseTrialResult.trialValue]
  ring

theorem trial_polynomial_value (p q : Polynomial ℂ) (ξ z : ℂ) (r D : ℝ) (j : ℕ) :
    NLAScalarNodeAvoidance.trialValue D j (p.eval ξ) (((r:ℂ)*z)*q.eval ξ)=
      (p-Polynomial.C ((r:ℂ)*NLAPhaseTrialResult.trialValue z D j)*q).eval ξ := by
  rw [trial_with_multiplier]
  simp

theorem trial_eq_weighted (z : ℂ) (n J j : ℕ) :
    NLAPhaseTrialResult.trialValue z (NLAWeightedPhaseTrials.weightedDenominator n J) j=
      NLAWeightedPhaseTrials.weightedTrial n J z j := by
  rfl

theorem weighted_node_bound (p q : Polynomial ℂ) (ξ z : ℂ) (r : ℝ) (n J j : ℕ)
    (hn : 0<n) (hJ : 0<J)
    (h : NLAScalarNodeAvoidance.trialThreshold (NLAWeightedPhaseTrials.weightedDenominator n J) (p.eval ξ)≤
      ‖NLAScalarNodeAvoidance.trialValue (NLAWeightedPhaseTrials.weightedDenominator n J) j
        (p.eval ξ) (((r:ℂ)*z)*q.eval ξ)‖) :
    ‖p.eval ξ‖/(65536*(n:ℝ)*(J:ℝ))≤
      ‖(p-Polynomial.C ((r:ℂ)*NLAWeightedPhaseTrials.weightedTrial n J z j)*q).eval ξ‖ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hJR : (0:ℝ)<J := by exact_mod_cast hJ
  have hd : (0:ℝ)<10*NLAWeightedPhaseTrials.weightedDenominator n J := by
    unfold NLAWeightedPhaseTrials.weightedDenominator;positivity
  have hden : 10*NLAWeightedPhaseTrials.weightedDenominator n J≤65536*(n:ℝ)*(J:ℝ) := by
    unfold NLAWeightedPhaseTrials.weightedDenominator
    nlinarith [mul_pos hnR hJR]
  have hsmall := div_le_div_of_nonneg_left (norm_nonneg (p.eval ξ)) hd hden
  rw [trial_polynomial_value,trial_eq_weighted] at h
  exact hsmall.trans h

end NLAPhaseTrialAlgebra
