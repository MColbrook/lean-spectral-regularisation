module

public import SpectralRegularisation.Implementation.PhaseNearestCellWork

@[expose] public section

/-! Failure capture by one computed nearest trial. The runtime nearest index
is supplied only by its proved postcondition, never by a future success oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseNearestNodeAlgebra
open NLAScalarNodeAvoidance NLAPhaseNearestCell

def nodeTarget (D : ℝ) (a b : ℂ) : ℝ := D*(a/b-1).re

theorem large_b_ne_zero (a b : ℂ) (hb : ‖a‖/2<‖b‖) : b≠0 := by
  intro h
  rw [h,norm_zero] at hb
  have := norm_nonneg a
  linarith

theorem failed_trial_near_target (D : ℝ) (hD : 0<D) (a b : ℂ)
    (hb : ‖a‖/2<‖b‖) (j : ℕ)
    (hFail : ‖trialValue D j a b‖<trialThreshold D a) :
    |nodeTarget D a b-(j:ℝ)|<1/2 := by
  have hbn : b≠0 := large_b_ne_zero a b hb
  have hbp : 0<‖b‖ := norm_pos_iff.mpr hbn
  have hDne : D≠0 := ne_of_gt hD
  have hC : (D:ℂ)≠0 := by exact_mod_cast hDne
  have hc : a/b-1-((j:ℝ)/D:ℂ)=trialValue D j a b/b := by
    simp only [trialValue,trialScale,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div]
    field_simp
    <;> ring
  have hr : (trialValue D j a b/b).re=(a/b-1).re-(j:ℝ)/D := by
    rw [←hc]
    simp only [Complex.sub_re,←Complex.ofReal_div,Complex.ofReal_re]
  have ht : nodeTarget D a b-(j:ℝ)=D*(trialValue D j a b/b).re := by
    rw [hr]
    dsimp [nodeTarget]
    field_simp
    <;> ring
  have hf : 10*D*‖trialValue D j a b‖<‖a‖ := by
    have h := (lt_div_iff₀ (by positivity : 0<10*D)).mp hFail
    dsimp [trialThreshold] at hFail
    nlinarith [hFail]
  have hn : D*(‖trialValue D j a b‖/‖b‖)<1/2 := by
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hbp).mpr
    nlinarith [norm_nonneg (trialValue D j a b)]
  rw [ht,abs_mul,abs_of_pos hD]
  calc
    D*|(trialValue D j a b/b).re| ≤ D*‖trialValue D j a b/b‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (le_of_lt hD)
    _=D*(‖trialValue D j a b‖/‖b‖) := by rw [norm_div]
    _<1/2 := hn

theorem failure_is_nearest (D : ℝ) (hD : 0<D) (a b : ℂ)
    (hb : ‖a‖/2<‖b‖) (M q j : ℕ) (hj : j≤M)
    (hNearest : ∀ i : ℕ, i≤M → |nodeTarget D a b-(q:ℝ)|≤|nodeTarget D a b-(i:ℝ)|)
    (hFail : ‖trialValue D j a b‖<trialThreshold D a) : j=q := by
  symm
  exact unique_of_distance_lt_half (nodeTarget D a b) q j (hNearest j hj)
    (failed_trial_near_target D hD a b hb j hFail)

theorem unexcluded_passes (D : ℝ) (M : ℕ) (hD : 1≤D) (hM : 2*(M:ℝ)≤D)
    (a b : ℂ) (q j : ℕ) (hj : j≤M)
    (hNearest : ∀ i : ℕ, i≤M → |nodeTarget D a b-(q:ℝ)|≤|nodeTarget D a b-(i:ℝ)|)
    (hNotExcluded : j≠q ∨ trialThreshold D a≤‖trialValue D q a b‖) :
    trialThreshold D a≤‖trialValue D j a b‖ := by
  by_cases hb : ‖b‖≤‖a‖/2
  · exact small_b_all_trials_pass D M j hD hM hj a b hb
  by_contra h
  have hf : ‖trialValue D j a b‖<trialThreshold D a := lt_of_not_ge h
  have heq := failure_is_nearest D (by linarith) a b (lt_of_not_ge hb) M q j hj hNearest hf
  rcases hNotExcluded with hne|hq
  · exact hne heq
  · subst j
    exact not_lt_of_ge hq hf

end NLAPhaseNearestNodeAlgebra
