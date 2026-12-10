module

public import SpectralRegularisation.Implementation.RootBatchEstimatedNormWork
public import SpectralRegularisation.Implementation.RootBatchExecutedTaxicabScoreWork

@[expose] public section

/-! Accuracy with the two approximate squared-norm words admitted by
Proposition 6.5 and the observed nearest-neighbour gap. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate
  NLAResolventTrueVectors NLAResolventVectorAccuracy NLASpectralBounds
open scoped Matrix.Norms.L2Operator

def squaredNormEstimate (a t : ℝ) : Prop := 19*t^2/20 ≤ a ∧ a ≤ 21*t^2/20

theorem approximate_taxicab_score {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (pick : Selected D z) (near : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹^(60*n)) (inj : Function.Injective z)
    (mem : ℕ → ℝ) (src : ℕ) (words : ∀ i : Fin n, NLAPolynomialDegree.readComplex mem src i.val = z i)
    (i : Fin n) (U V : ℝ)
    (ru : squaredNormEstimate U ‖sourceRight D (z i) (pick.rc i)‖)
    (lv : squaredNormEstimate V ‖sourceLeft D (z i) (pick.lr i)‖) :
    let d := NLAFastL1Nearest.gap n mem src i.val
    let P := ‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖
    let ratio := Real.sqrt U * Real.sqrt V / (P*d)
    0 < d ∧ 0 < P ∧ trueRatio D i / 4 ≤ ratio ∧ ratio ≤ 4 * trueRatio D i ∧
      (U/P^2)*V/d^2 = ratio^2 := by
  intro d P ratio
  obtain ⟨_, _, rx, ly, _, pc⟩ := source_resolvent_vector_accuracy D i (z i) (near i)
    (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have ev := selected_true_eigenvectors D i (z i) (near i) (pick.rr i) (pick.rc i)
    (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have pairing := selected_true_pairing_lower D i (z i) (near i) (pick.rr i) (pick.rc i)
    (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have pp : 0 < ‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖ :=
    (pow_pos (inv_pos.mpr (by linarith [D.H_large] : 0 < D.H)) (18*n)).trans_le pairing
  have gp := (nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i
    (fin_has_other_index D.dimension i)).1
  have geom := NLAFastL1Nearest.squared_gap_comparison n D.dimension mem src i.val i.isLt
  rw [raw_gap_eq_square D.dimension mem src z words inj i] at geom
  have gq := nearest_quarter D z near inj i
  obtain ⟨gl, gu⟩ := taxicab_gap_quarter_window gp (NLAFastL1Nearest.gap_nonnegative n mem src i.val)
    (by linarith only [gq.1]) (by linarith only [gq.2]) geom.1 geom.2
  obtain ⟨u0, xl, xu⟩ := estimated_norm_quarter D.dimension (norm_nonneg _) (norm_nonneg _) rx ru.1 ru.2
  obtain ⟨v0, yl, yu⟩ := estimated_norm_quarter D.dimension (norm_nonneg _) (norm_nonneg _) ly lv.1 lv.2
  have pq := small_error_quarter D.dimension (norm_nonneg _) pc
  have pl : 3*‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖/4 ≤ P := by
    dsimp only [P]; linarith only [pq.1]
  have pu : P ≤ 5*‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖/4 := by
    dsimp only [P]; linarith only [pq.2]
  have h := taxicab_ratio_four (norm_pos_iff.mpr ev.1) (norm_pos_iff.mpr ev.2.1) pp gp
    xl xu yl yu pl pu gl gu
  have ident : ‖sourceRight D (D.μ i) (pick.rc i)‖ * ‖sourceLeft D (D.μ i) (pick.lr i)‖ /
      (‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖ * nearestGap D.μ i) = trueRatio D i := by
    rw [projector_pairing_identity D z pick i (near i), mul_div_mul_left _ _ pp.ne']
    rfl
  have bounds : trueRatio D i/4 ≤ ratio ∧ ratio ≤ 4*trueRatio D i := by rw [←ident]; exact h
  refine ⟨by dsimp only [d]; linarith only [gl,gp],by linarith only [pl,pp],bounds.1,bounds.2,?_⟩
  dsimp only [ratio]
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt u0,Real.sq_sqrt v0]
  ring

end NLARootBatch
end
