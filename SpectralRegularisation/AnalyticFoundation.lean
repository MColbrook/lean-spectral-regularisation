/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license; see LICENSE.
AI-assisted development by OpenAI Codex. See formalization.yaml.
-/
module

public import SpectralRegularisation.MachineFoundation

@[expose] public section

/-! Quantitative Jensen bridge, adapted from Stefan Kebekus and Mathlib, Apache-2.0. -/

noncomputable section

namespace NLAJensenBounds

open MeromorphicOn Metric Real Set

/-- The real-valued sum of the integer zero/pole divisor on a closed disk.
Under the analytic and nonzero-centre hypotheses below there are no poles,
so this counts the zeros with their analytic multiplicities. -/
def zeroMultiplicitySum (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ u, (divisor f (closedBall c |r|) u : ℝ)

/-- Circle-mean logarithmic growth, written as a difference so no pointwise
logarithm-of-a-ratio convention at boundary zeros is hidden in the notation. -/
def logarithmicMeanGrowth (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℝ :=
  circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖

theorem zeroMultiplicitySum_nonneg (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) :
    0 ≤ zeroMultiplicitySum f c r := by
  unfold zeroMultiplicitySum
  apply finsum_nonneg
  intro u
  exact_mod_cast hf.divisor_nonneg u

/-- Jensen's formula with positive radius and the centre term subtracted.
Zeros on the outer circle have zero logarithmic weight. -/
theorem logarithmicMeanGrowth_eq_divisor (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    logarithmicMeanGrowth f c R =
      ∑ᶠ u, (divisor f (closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) := by
  have hJ := hf.circleAverage_log_norm hR.ne' hfc
  unfold logarithmicMeanGrowth
  simpa only [add_sub_cancel_right] using
    congrArg (fun x => x - Real.log ‖f c‖) hJ

/-- Every zero in the smaller closed disk contributes at least log(R/r) to
the outer circle mean. No lower bound such as one on a boundary modulus is
needed, and zeros on the outer circle are allowed. -/
theorem zeroMultiplicitySum_mul_log_le_meanGrowth
    (f : ℂ → ℂ) (c : ℂ) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    zeroMultiplicitySum f c r * Real.log (R / r) ≤ logarithmicMeanGrowth f c R := by
  have hR : 0 < R := hr.trans hrR
  have hrabs : 0 < |r| := by simpa only [abs_of_pos hr] using hr
  have hRadius : |r| < |R| := by simpa only [abs_of_pos hr, abs_of_pos hR] using hrR
  rw [logarithmicMeanGrowth_eq_divisor f c R hR hf hfc]
  unfold zeroMultiplicitySum
  rw [finsum_mul]
  refine finsum_le_finsum ?_ ?_ fun u => ?_
  · exact (divisor f (closedBall c |r|)).finiteSupport (isCompact_closedBall ..) |>.subset
      fun _ _ => by simp_all
  · exact (divisor f (closedBall c |R|)).finiteSupport (isCompact_closedBall ..) |>.subset
      fun _ _ => by simp_all
  · by_cases h1 : u ∈ closedBall c |R|
    · by_cases h2 : u ∈ closedBall c |r|
      · simp only [(hf.mono (closedBall_subset_closedBall hRadius.le)), h2,
          AnalyticOnNhd.divisor_apply, hf, h1]
        by_cases! h3 : u = c
        · rw [h3, (hf c (by simp)).analyticOrderAt_eq_zero.mpr hfc]
          simp
        · simp +singlePass only [← log_abs]
          gcongr 2
          · simp
          · have : ‖c - u‖ ≠ 0 := by simpa [sub_eq_zero] using h3.symm
            have hnorm : ‖c - u‖ ≤ r := by
              simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hr] using h2
            rw [abs_of_pos (div_pos hR hr),
              abs_of_nonneg (by positivity : 0 ≤ R * ‖c - u‖⁻¹), ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left hR.le
              (lt_of_le_of_ne (norm_nonneg _) this.symm) hnorm
      · simp only [h2, not_false_eq_true, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
          Int.cast_zero, zero_mul]
        refine mul_nonneg (mod_cast hf.divisor_nonneg ..) ?_
        apply log_abs _ ▸ log_nonneg
        simp only [mem_closedBall, dist_eq_norm', not_le] at h1 h2
        have : ‖c - u‖ ≠ 0 := (hrabs.trans h2).ne'
        simpa [field] using h1
    · have : u ∉ closedBall c |r| := by
        simp_all
        linarith
      simp [h1, this]

/-- A supplied lower bound on the multiplicity count gives a quantitative
lower bound on the circle-mean logarithmic growth. -/
theorem count_lower_bound_implies_meanGrowth
    (f : ℂ → ℂ) (c : ℂ) (r R K : ℝ) (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0)
    (hcount : K ≤ zeroMultiplicitySum f c r) :
    K * Real.log (R / r) ≤ logarithmicMeanGrowth f c R := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  exact (mul_le_mul_of_nonneg_right hcount hlog.le).trans
    (zeroMultiplicitySum_mul_log_le_meanGrowth f c r R hr hrR hf hfc)

/-- Base-two form of the previous consequence, matching the logarithm
convention in the source collision lemma. -/
theorem count_lower_bound_implies_meanGrowth_base_two
    (f : ℂ → ℂ) (c : ℂ) (r R K : ℝ) (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0)
    (hcount : K ≤ zeroMultiplicitySum f c r) :
    K * (Real.log (R / r) / Real.log 2) ≤
      logarithmicMeanGrowth f c R / Real.log 2 := by
  have h := count_lower_bound_implies_meanGrowth f c r R K hr hrR hf hfc hcount
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right h htwo.le)

/-- Direct one-radius interface for the source collision count: if at least
half of k marked indices are paid for by zeros in |t|≤2r, those zeros force
the indicated mean growth on the radius-h circle. The count hypothesis is
explicit and is not a proved claim about a discriminant in this file. -/
theorem half_marked_collision_count_implies_meanGrowth
    (g : ℂ → ℂ) (r h : ℝ) (k : ℕ) (hr : 0 < r) (hsmall : 2 * r < h)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 h)) (hg0 : g 0 ≠ 0)
    (hcount : (k : ℝ) / 2 ≤ zeroMultiplicitySum g 0 (2 * r)) :
    ((k : ℝ) / 2) * (Real.log (h / (2 * r)) / Real.log 2) ≤
      logarithmicMeanGrowth g 0 h / Real.log 2 := by
  exact count_lower_bound_implies_meanGrowth_base_two g 0 (2 * r) h ((k : ℝ) / 2)
    (by positivity) hsmall (by simpa only [abs_of_pos ((by positivity : 0 < 2 * r).trans hsmall)] using hg)
    hg0 hcount

/-- A polynomial-evaluation specialization supplies analyticity automatically.
The explicit count still uses analytic multiplicity: identifying it with a
particular enumerated discriminant-root count remains an integration lemma. -/
theorem polynomial_half_marked_collision_count_implies_meanGrowth
    (p : Polynomial ℂ) (r h : ℝ) (k : ℕ) (hr : 0 < r) (hsmall : 2 * r < h)
    (hp0 : p.eval 0 ≠ 0)
    (hcount : (k : ℝ) / 2 ≤ zeroMultiplicitySum (fun z => p.eval z) 0 (2 * r)) :
    ((k : ℝ) / 2) * (Real.log (h / (2 * r)) / Real.log 2) ≤
      logarithmicMeanGrowth (fun z => p.eval z) 0 h / Real.log 2 := by
  exact half_marked_collision_count_implies_meanGrowth (fun z => p.eval z) r h k hr hsmall
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (by intro z hz; trivial)) hp0 hcount

end NLAJensenBounds

end

/-! All-threshold Jensen counting and weighted finite layer-cake comparison. -/

noncomputable section

namespace NLAJensenLayerCake

open MeasureTheory Measure Set
open MeromorphicOn Metric Real
open scoped BigOperators ENNReal

theorem count_set_eq_card {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : α → Prop) [DecidablePred P] :
    Measure.count {i | P i} = ((Finset.univ.filter P).card : ℝ≥0∞) := by
  have hs : {i | P i} = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext i
    simp
  rw [hs, Measure.count_apply_finset]

/-- Finite layer-cake comparison. Strict lower tails may be dominated by closed
upper tails: their equality cases have no effect on the layer-cake integral. -/
theorem sum_le_of_all_tail_counts {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hcount : ∀ t > 0,
      ((Finset.univ.filter (fun i => t < f i)).card : ℝ) ≤
        C * ((Finset.univ.filter (fun j => t ≤ g j)).card : ℝ)) :
    ∑ i, f i ≤ C * ∑ j, g j := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hfL := lintegral_eq_lintegral_meas_lt (μ := (Measure.count : Measure α))
    (ae_of_all _ hf) (measurable_of_finite f).aemeasurable
  have hgL := lintegral_eq_lintegral_meas_le (μ := (Measure.count : Measure β))
    (ae_of_all _ hg) (measurable_of_finite g).aemeasurable
  have hcompare :
      (∫⁻ t in Ioi 0, Measure.count {i : α | t < f i}) ≤
        ENNReal.ofReal C * ∫⁻ t in Ioi 0, Measure.count {j : β | t ≤ g j} := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [count_set_eq_card, count_set_eq_card]
    have hc := ENNReal.ofReal_le_ofReal (hcount t ht)
    simpa only [ENNReal.ofReal_mul hC, ENNReal.ofReal_natCast] using hc
  rw [← hfL, ← hgL] at hcompare
  simp only [lintegral_count, tsum_fintype] at hcompare
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hg j), ← ENNReal.ofReal_mul hC] at hcompare
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Finset.sum_nonneg (fun j _ => hg j)))).mp hcompare

/-- Natural-logarithm positive part, including the source convention at zero. -/
def logPlus (x : ℝ) : ℝ := Real.log (max 1 x)

theorem logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x :=
  Real.log_nonneg (le_max_left _ _)

theorem lt_logPlus_iff (x t : ℝ) (ht : 0 < t) :
    t < logPlus x ↔ Real.exp t < x := by
  have hpos : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  rw [logPlus, Real.lt_log_iff_exp_lt hpos, lt_max_iff]
  simp only [not_lt_of_ge hexp.le, false_or]

theorem le_logPlus_iff (x t : ℝ) (ht : 0 < t) :
    t ≤ logPlus x ↔ Real.exp t ≤ x := by
  have hpos : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  rw [logPlus, Real.le_log_iff_exp_le hpos, le_max_iff]
  simp only [not_le_of_gt hexp, false_or]

theorem lt_logPlus_marked_iff (h a s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    t < logPlus (h * a / (8 * s)) ↔ 8 * s < (h / Real.exp t) * a := by
  rw [lt_logPlus_iff _ _ ht, lt_div_iff₀ (mul_pos (by norm_num) hs),
    div_mul_eq_mul_div, lt_div_iff₀ (Real.exp_pos t)]
  rw [mul_comm (Real.exp t)]

theorem le_logPlus_radius_iff (h ρ t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    t ≤ logPlus (h / ρ) ↔ ρ ≤ h / Real.exp t := by
  rw [le_logPlus_iff _ _ ht, le_div_iff₀ hρ, le_div_iff₀ (Real.exp_pos t)]
  rw [mul_comm (Real.exp t)]

/-- All positive-radius count bounds retain information across thresholds and
therefore control the full sum of positive logarithms, rather than only one
radius times one count. Root radii are listed with multiplicity. -/
theorem sum_logPlus_le_of_radial_counts {α β : Type*} [Fintype α] [Fintype β]
    (a s : α → ℝ) (ρ : β → ℝ) (h : ℝ) (hh : 0 < h) (hs : ∀ i, 0 < s i)
    (hρ : ∀ j, 0 < ρ j)
    (hcount : ∀ x > 0,
      ((Finset.univ.filter (fun i => 8 * s i < x * a i)).card : ℝ) ≤
        2 * ((Finset.univ.filter (fun j => ρ j ≤ x)).card : ℝ)) :
    (∑ i, logPlus (h * a i / (8 * s i))) ≤ 2 * ∑ j, logPlus (h / ρ j) := by
  apply sum_le_of_all_tail_counts _ _ 2 (by norm_num)
    (fun i => logPlus_nonneg _) (fun j => logPlus_nonneg _)
  intro t ht
  simp_rw [lt_logPlus_marked_iff _ _ _ _ (hs _) ht,
    le_logPlus_radius_iff _ _ _ (hρ _) ht]
  exact hcount (h / Real.exp t) (div_pos hh (Real.exp_pos t))

/-- Source-radius form: a half-count in the closed disk of radius `2*r`,
for every positive `r`, implies the full sum with denominator `8*s_i`. -/
theorem half_sum_logPlus_le_of_collision_counts {α β : Type*} [Fintype α] [Fintype β]
    (a s : α → ℝ) (ρ : β → ℝ) (h : ℝ) (hh : 0 < h) (hs : ∀ i, 0 < s i)
    (hρ : ∀ j, 0 < ρ j)
    (hcount : ∀ r > 0,
      ((Finset.univ.filter (fun i => 4 * s i < r * a i)).card : ℝ) / 2 ≤
        ((Finset.univ.filter (fun j => ρ j ≤ 2 * r)).card : ℝ)) :
    (1 / 2 : ℝ) * (∑ i, logPlus (h * a i / (8 * s i))) ≤
      ∑ j, logPlus (h / ρ j) := by
  have hsum := sum_logPlus_le_of_radial_counts a s ρ h hh hs hρ (by
    intro x hx
    have hc := hcount (x / 2) (by positivity)
    have hfilter : Finset.univ.filter (fun i => 4 * s i < (x / 2) * a i) =
        Finset.univ.filter (fun i => 8 * s i < x * a i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hi <;> nlinarith
    rw [hfilter, show 2 * (x / 2) = x by ring] at hc
    linarith)
  linarith

/-- Multiplicity-weighted finite layer cake, implemented by repeating each
point exactly its natural multiplicity rather than discarding repeated roots. -/
theorem sum_le_of_all_weighted_tail_counts {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (d : β → ℕ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hcount : ∀ t > 0,
      ((Finset.univ.filter (fun i => t < f i)).card : ℝ) ≤
        C * ∑ j, if t ≤ g j then (d j : ℝ) else 0) :
    ∑ i, f i ≤ C * ∑ j, (d j : ℝ) * g j := by
  classical
  have hc := sum_le_of_all_tail_counts f (fun j : Σ j : β, Fin (d j) => g j.1)
    C hC hf (fun j => hg j.1) (by
      intro t ht
      convert hcount t ht using 1
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Fintype.sum_sigma]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp_all)
  simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hc

theorem sum_logPlus_le_of_weighted_radial_counts {α β : Type*} [Fintype α] [Fintype β]
    (a s : α → ℝ) (ρ : β → ℝ) (d : β → ℕ) (h : ℝ) (hh : 0 < h)
    (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hcount : ∀ x > 0, x < h →
      ((Finset.univ.filter (fun i => 8 * s i < x * a i)).card : ℝ) ≤
        2 * ∑ j, if ρ j ≤ x then (d j : ℝ) else 0) :
    (∑ i, logPlus (h * a i / (8 * s i))) ≤
      2 * ∑ j, (d j : ℝ) * logPlus (h / ρ j) := by
  apply sum_le_of_all_weighted_tail_counts _ _ d 2 (by norm_num)
    (fun i => logPlus_nonneg _) (fun j => logPlus_nonneg _)
  intro t ht
  simp_rw [lt_logPlus_marked_iff _ _ _ _ (hs _) ht,
    le_logPlus_radius_iff _ _ _ (hρ _) ht]
  apply hcount (h / Real.exp t) (div_pos hh (Real.exp_pos t))
  apply (div_lt_iff₀ (Real.exp_pos t)).2
  nlinarith [Real.one_lt_exp_iff.mpr ht]

/-- Analytic multiplicities restrict exactly to the smaller closed disk. -/
theorem divisor_restrict_closedBall (f : ℂ → ℂ) (h x : ℝ) (_hx : 0 < x) (hxh : x < h)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 h)) (u : ℂ) :
    divisor f (closedBall 0 x) u =
      if ‖u‖ ≤ x then divisor f (closedBall 0 h) u else 0 := by
  by_cases hu : ‖u‖ ≤ x
  · have huSmall : u ∈ closedBall (0 : ℂ) x := by simpa using hu
    have huBig : u ∈ closedBall (0 : ℂ) h := by
      exact closedBall_subset_closedBall hxh.le huSmall
    rw [ite_eq_left hu, (hf.mono (closedBall_subset_closedBall hxh.le)).divisor_apply huSmall,
      hf.divisor_apply huBig]
  · have huSmall : u ∉ closedBall (0 : ℂ) x := by simpa using hu
    rw [ite_eq_right hu, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huSmall]

theorem divisor_small_sum_eq_finite_sum (f : ℂ → ℂ) (h x : ℝ) (hx : 0 < x) (hxh : x < h)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 h)) (t : Finset ℂ)
    (hcover : ∀ u, divisor f (closedBall 0 h) u ≠ 0 → u ∈ t) :
    (∑ᶠ u, (divisor f (closedBall 0 x) u : ℝ)) =
      ∑ u ∈ t, if ‖u‖ ≤ x then (divisor f (closedBall 0 h) u : ℝ) else 0 := by
  classical
  simp_rw [divisor_restrict_closedBall f h x hx hxh hf, Int.cast_ite, Int.cast_zero]
  apply finsum_eq_sum_of_support_subset
  intro u hu
  apply hcover
  intro hz
  simp only [Function.mem_support, ne_eq] at hu
  simp [hz] at hu

/-- Full all-threshold Jensen consequence in the source's exact constants.
The collision count is an explicit hypothesis about analytic multiplicities;
no matrix/discriminant or branched-cover count is asserted in this theorem.
Only radii `2*r < h` are needed because larger zeros have zero Jensen weight. -/
theorem half_sum_logPlus_le_meanGrowth_of_collision_counts {α : Type*} [Fintype α]
    (f : ℂ → ℂ) (a s : α → ℝ) (h : ℝ) (hh : 0 < h) (hs : ∀ i, 0 < s i)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 h)) (hf0 : f 0 ≠ 0)
    (hcount : ∀ r > 0, 2 * r < h →
      ((Finset.univ.filter (fun i => 4 * s i < r * a i)).card : ℝ) / 2 ≤
        ∑ᶠ u, (divisor f (closedBall 0 (2 * r)) u : ℝ)) :
    (1 / 2 : ℝ) * (∑ i, logPlus (h * a i / (8 * s i))) ≤
      circleAverage (fun z => Real.log ‖f z‖) 0 h - Real.log ‖f 0‖ := by
  classical
  have hfabs : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |h|) := by
    simpa only [abs_of_pos hh] using hf
  let D := divisor f (closedBall (0 : ℂ) |h|)
  have hfin := D.finiteSupport (isCompact_closedBall ..)
  let t : Finset ℂ := hfin.toFinset
  have hmem (u : ℂ) : u ∈ t ↔ D u ≠ 0 := by
    simp only [t, Set.Finite.mem_toFinset, Function.mem_support]
  have hcast (u : ℂ) : ((D u).toNat : ℝ) = (D u : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hfabs.divisor_nonneg u)
  have hD0 : D 0 = 0 := by
    dsimp [D]
    have hzeroMem : (0 : ℂ) ∈ closedBall (0 : ℂ) |h| := by simp
    rw [hfabs.divisor_apply hzeroMem, (hfabs 0 hzeroMem).analyticOrderAt_eq_zero.mpr hf0]
    simp
  have hroot (u : t) : 0 < ‖(u : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro hu
    have hne := (hmem u).mp u.property
    apply hne
    simpa only [hu] using hD0
  have hroot_bound (u : t) : ‖(u : ℂ)‖ ≤ h := by
    by_contra hu
    have hnot : (u : ℂ) ∉ closedBall (0 : ℂ) |h| := by
      simpa only [mem_closedBall, dist_zero_right, abs_of_pos hh] using hu
    exact (hmem u).mp u.property (D.apply_eq_zero_of_notMem hnot)
  have hsum := sum_logPlus_le_of_weighted_radial_counts a s
    (fun u : t => ‖(u : ℂ)‖) (fun u : t => (D u).toNat) h hh hs hroot (by
      intro x hx hxh
      have hc := hcount (x / 2) (by positivity) (by linarith)
      have hfilter : Finset.univ.filter (fun i => 4 * s i < (x / 2) * a i) =
          Finset.univ.filter (fun i => 8 * s i < x * a i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro hi <;> nlinarith
      rw [hfilter, show 2 * (x / 2) = x by ring,
        divisor_small_sum_eq_finite_sum f |h| x hx (by simpa only [abs_of_pos hh] using hxh)
          hfabs t (fun u hu => (hmem u).mpr hu)] at hc
      have heq : (∑ u : t, if ‖(u : ℂ)‖ ≤ x then ((D u).toNat : ℝ) else 0) =
          ∑ u ∈ t, if ‖u‖ ≤ x then (D u : ℝ) else 0 := by
        simp_rw [hcast]
        exact Finset.sum_coe_sort t (fun u => if ‖u‖ ≤ x then (D u : ℝ) else 0)
      rw [heq]
      linarith)
  have hJ := hfabs.circleAverage_log_norm hh.ne' hf0
  have hJ' := congrArg (fun y => y - Real.log ‖f 0‖) hJ
  simp only [add_sub_cancel_right, zero_sub, norm_neg] at hJ'
  have hfinite : (∑ᶠ u, (D u : ℝ) * Real.log (h * ‖u‖⁻¹)) =
      ∑ u ∈ t, (D u : ℝ) * Real.log (h * ‖u‖⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    apply (hmem u).mpr
    intro hz
    simp only [Function.mem_support, ne_eq] at hu
    simp [hz] at hu
  change _ = ∑ᶠ u, (D u : ℝ) * Real.log (h * ‖u‖⁻¹) at hJ'
  rw [hfinite] at hJ'
  have hweighted : (∑ u : t, ((D u).toNat : ℝ) * logPlus (h / ‖(u : ℂ)‖)) =
      ∑ u ∈ t, (D u : ℝ) * Real.log (h * ‖u‖⁻¹) := by
    simp_rw [hcast]
    rw [← Finset.sum_coe_sort t]
    apply Finset.sum_congr rfl
    intro u hu
    have hratio : 1 ≤ h / ‖(u : ℂ)‖ := (one_le_div (hroot u)).mpr (hroot_bound u)
    rw [logPlus, max_eq_right hratio, div_eq_mul_inv]
  rw [hweighted, ← hJ'] at hsum
  linarith

/-- The source's base-two positive logarithm, with zero overlap contributing zero. -/
def logTwoPlus (x : ℝ) : ℝ := logPlus x / Real.log 2

/-- All positive source radii imply the complete base-two sum in Lemma 2.1. -/
theorem half_sum_logTwoPlus_le_meanGrowth_of_collision_counts {α : Type*} [Fintype α]
    (f : ℂ → ℂ) (a s : α → ℝ) (h : ℝ) (hh : 0 < h) (hs : ∀ i, 0 < s i)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 h)) (hf0 : f 0 ≠ 0)
    (hcount : ∀ r > 0,
      ((Finset.univ.filter (fun i => 4 * s i < r * a i)).card : ℝ) / 2 ≤
        ∑ᶠ u, (divisor f (closedBall 0 (2 * r)) u : ℝ)) :
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * a i / (8 * s i))) ≤
      (circleAverage (fun z => Real.log ‖f z‖) 0 h - Real.log ‖f 0‖) / Real.log 2 := by
  have hc := half_sum_logPlus_le_meanGrowth_of_collision_counts f a s h hh hs hf hf0
    (fun r hr _ => hcount r hr)
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hd := div_le_div_of_nonneg_right hc htwo.le
  simpa only [logTwoPlus, Finset.sum_div, mul_div_assoc] using hd

/-- Polynomial evaluation supplies all analytic hypotheses automatically.
The all-radius multiplicity count and nonzero discriminant centre remain
explicit inputs, not assumed completed matrix or branched-cover theorems. -/
theorem polynomial_half_sum_logTwoPlus_le_meanGrowth_of_collision_counts
    {α : Type*} [Fintype α] (p : Polynomial ℂ) (a s : α → ℝ)
    (h : ℝ) (hh : 0 < h) (hs : ∀ i, 0 < s i) (hp0 : p.eval 0 ≠ 0)
    (hcount : ∀ r > 0,
      ((Finset.univ.filter (fun i => 4 * s i < r * a i)).card : ℝ) / 2 ≤
        ∑ᶠ u, (divisor (fun z => p.eval z) (closedBall 0 (2 * r)) u : ℝ)) :
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * a i / (8 * s i))) ≤
      (circleAverage (fun z => Real.log ‖p.eval z‖) 0 h - Real.log ‖p.eval 0‖) / Real.log 2 := by
  exact half_sum_logTwoPlus_le_meanGrowth_of_collision_counts (fun z => p.eval z)
    a s h hh hs ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (by intro z hz; trivial)) hp0 hcount

end NLAJensenLayerCake

end

/-! Attained circle maximum and logarithmic circle-mean comparison, including boundary zeros. -/

noncomputable section

namespace NLAJensenMaximum

open Real Metric MeromorphicOn Set Filter

/-- A nonzero centre excludes local identically-zero pieces on the connected
closed disk, so the boundary zeros are discrete within the circle. -/
theorem analytic_nonzero_codiscrete_circle (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (_hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≠ 0 := by
  have hc : c ∈ closedBall c |R| := by simp
  have horder : meromorphicOrderAt f c ≠ ⊤ := by
    rw [(hf c hc).meromorphicOrderAt_eq, (hf c hc).analyticOrderAt_eq_zero.mpr hfc]
    simp
  have hall : ∀ z ∈ closedBall c |R|, meromorphicOrderAt f z ≠ ⊤ :=
    (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      ⟨⟨c, hc⟩, (convex_closedBall c |R|).isPreconnected⟩).mp ⟨c, hc, horder⟩
  exact codiscreteWithin_mono sphere_subset_closedBall
    (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero hall)

/-- The source's logarithm of the modulus ratio agrees off the discrete zeros
with the difference of logarithms used by Mathlib's Jensen formula. -/
theorem log_norm_ratio_eq_codiscrete (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    (fun z => Real.log (‖f z‖ / ‖f c‖)) =ᶠ[codiscreteWithin (sphere c |R|)]
      (fun z => Real.log ‖f z‖ - Real.log ‖f c‖) := by
  filter_upwards [analytic_nonzero_codiscrete_circle f c R hR hf hfc] with z hz
  exact Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hfc)

theorem circleIntegrable_log_norm_ratio (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    CircleIntegrable (fun z => Real.log (‖f z‖ / ‖f c‖)) c R := by
  apply CircleIntegrable.congr_codiscreteWithin
    (log_norm_ratio_eq_codiscrete f c R hR hf hfc).symm
  exact ((hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm).sub
    (circleIntegrable_const (Real.log ‖f c‖) c R)

theorem circleAverage_log_norm_ratio (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    circleAverage (fun z => Real.log (‖f z‖ / ‖f c‖)) c R =
      circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  rw [circleAverage_congr_codiscreteWithin
    (log_norm_ratio_eq_codiscrete f c R hR hf hfc) hR.ne']
  rw [circleAverage_fun_sub
    ((hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
    (circleIntegrable_const (Real.log ‖f c‖) c R), circleAverage_const]

/-- Upper bound with a positive real modulus bound, allowing M<1 and zeros
on the circle. At zeros the logarithm is replaced only on a discrete set. -/
theorem circleAverage_log_norm_le_log_of_bound (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : R ≠ 0) (_hM : 0 < M)
    (hInt : CircleIntegrable (fun z => Real.log ‖f z‖) c R)
    (hne : ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≠ 0)
    (hbound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
    circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
  classical
  let F : ℂ → ℝ := fun z => if f z = 0 then Real.log M else Real.log ‖f z‖
  have heq : (fun z => Real.log ‖f z‖) =ᶠ[codiscreteWithin (sphere c |R|)] F := by
    filter_upwards [hne] with z hz
    simp only [F, hz, ite_false]
  rw [circleAverage_congr_codiscreteWithin heq hR]
  apply circleAverage_mono_on_of_le_circle (CircleIntegrable.congr_codiscreteWithin heq hInt)
  intro z hz
  dsimp [F]
  split_ifs with hzero
  · exact le_rfl
  · exact Real.log_le_log (norm_pos_iff.mpr hzero) (hbound z hz)

theorem analytic_circleAverage_log_norm_le_log_of_bound (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hfc : f c ≠ 0) (hbound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
    circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
  exact circleAverage_log_norm_le_log_of_bound f c R M hR.ne' hM
    ((hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
    (analytic_nonzero_codiscrete_circle f c R hR hf hfc) hbound

theorem meanGrowth_le_log_bound_ratio (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hfc : f c ≠ 0) (hbound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
    circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ ≤
      Real.log (M / ‖f c‖) := by
  rw [Real.log_div hM.ne' (norm_ne_zero_iff.mpr hfc)]
  exact sub_le_sub_right
    (analytic_circleAverage_log_norm_le_log_of_bound f c R M hR hM hf hfc hbound) _

theorem meanGrowth_base_two_le_log_bound_ratio (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hfc : f c ≠ 0) (hbound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
    (circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖) / Real.log 2 ≤
      Real.log (M / ‖f c‖) / Real.log 2 := by
  exact div_le_div_of_nonneg_right (meanGrowth_le_log_bound_ratio f c R M hR hM hf hfc hbound)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Average of the actual base-two logarithm of the modulus ratio, rather than
an informal pointwise replacement at its boundary zeros. -/
theorem circleAverage_log_norm_ratio_base_two (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    circleAverage (fun z => Real.log (‖f z‖ / ‖f c‖) / Real.log 2) c R =
      (circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖) / Real.log 2 := by
  calc
    _ = (Real.log 2)⁻¹ * circleAverage (fun z => Real.log (‖f z‖ / ‖f c‖)) c R := by
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (circleAverage_fun_smul (a := (Real.log 2)⁻¹)
          (f := fun z => Real.log (‖f z‖ / ‖f c‖)) (c := c) (R := R))
    _ = _ := by rw [circleAverage_log_norm_ratio f c R hR hf hfc]; ring

/-- Explicit angular-integral representation used in the manuscript. -/
theorem angularMean_log_norm_ratio_base_two (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (‖f (circleMap c R θ)‖ / ‖f c‖) / Real.log 2) =
      (circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖) / Real.log 2 := by
  simpa only [circleAverage_def, smul_eq_mul] using
    circleAverage_log_norm_ratio_base_two f c R hR hf hfc

theorem angularMean_base_two_le_log_bound_ratio (f : ℂ → ℂ) (c : ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M) (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (hfc : f c ≠ 0) (hbound : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (‖f (circleMap c R θ)‖ / ‖f c‖) / Real.log 2) ≤
      Real.log (M / ‖f c‖) / Real.log 2 := by
  rw [angularMean_log_norm_ratio_base_two f c R hR hf hfc]
  exact meanGrowth_base_two_le_log_bound_ratio f c R M hR hM hf hfc hbound

/-- The actual circle maximum, independent of any supplied numerical bound. -/
def circleMaximumNorm (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' sphere c |R|)

/-- Maximum modulus supplies an attained positive boundary maximum, also
bounding the whole closed disk and hence its nonzero centre. -/
theorem exists_circle_modulus_max (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    ∃ z ∈ sphere c |R|, 0 < ‖f z‖ ∧
      ∀ w ∈ closedBall c |R|, ‖f w‖ ≤ ‖f z‖ := by
  have habs : 0 < |R| := by simpa only [abs_of_pos hR] using hR
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (f := f) (U := ball c |R|) isBounded_ball
    ⟨c, by simpa using habs⟩ (hf.differentiableOn.diffContOnCl_ball subset_rfl)
  have hbound : ∀ w ∈ closedBall c |R|, ‖f w‖ ≤ ‖f z‖ := by
    intro w hw
    apply hmax
    simpa only [closure_ball c habs.ne'] using hw
  refine ⟨z, frontier_ball_subset_sphere hz, ?_, hbound⟩
  exact (norm_pos_iff.mpr hfc).trans_le (hbound c (by simp))

theorem circleMaximumNorm_attained_pos_and_bound (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    ∃ z ∈ sphere c |R|, circleMaximumNorm f c R = ‖f z‖ ∧
      0 < circleMaximumNorm f c R ∧
      ∀ w ∈ closedBall c |R|, ‖f w‖ ≤ circleMaximumNorm f c R := by
  obtain ⟨z, hz, hpos, hbound⟩ := exists_circle_modulus_max f c R hR hf hfc
  have hg : IsGreatest ((fun w => ‖f w‖) '' sphere c |R|) ‖f z‖ := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro x ⟨w, hw, rfl⟩
    exact hbound w (sphere_subset_closedBall hw)
  have heq : circleMaximumNorm f c R = ‖f z‖ := hg.csSup_eq
  exact ⟨z, hz, heq, heq.symm ▸ hpos, fun w hw => heq.symm ▸ hbound w hw⟩

/-- The manuscript's mean-versus-maximum inequality, with the maximum actually
constructed rather than assumed as an oracle. Boundary zeros and maxima below
one are permitted. -/
theorem meanGrowth_base_two_le_log_circleMaximum_ratio (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    (circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖) / Real.log 2 ≤
      Real.log (circleMaximumNorm f c R / ‖f c‖) / Real.log 2 := by
  obtain ⟨z, hz, heq, hpos, hbound⟩ := circleMaximumNorm_attained_pos_and_bound f c R hR hf hfc
  exact meanGrowth_base_two_le_log_bound_ratio f c R (circleMaximumNorm f c R)
    hR hpos hf hfc (fun w hw => hbound w (sphere_subset_closedBall hw))

theorem angularMean_base_two_le_log_circleMaximum_ratio (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (‖f (circleMap c R θ)‖ / ‖f c‖) / Real.log 2) ≤
      Real.log (circleMaximumNorm f c R / ‖f c‖) / Real.log 2 := by
  rw [angularMean_log_norm_ratio_base_two f c R hR hf hfc]
  exact meanGrowth_base_two_le_log_circleMaximum_ratio f c R hR hf hfc

theorem polynomial_angularMean_base_two_le_log_circleMaximum_ratio
    (p : Polynomial ℂ) (R : ℝ) (hR : 0 < R) (hp0 : p.eval 0 ≠ 0) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (‖p.eval (circleMap 0 R θ)‖ / ‖p.eval 0‖) / Real.log 2) ≤
      Real.log (circleMaximumNorm (fun z => p.eval z) 0 R / ‖p.eval 0‖) / Real.log 2 := by
  exact angularMean_base_two_le_log_circleMaximum_ratio (fun z => p.eval z) 0 R hR
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (by intro z hz; trivial)) hp0

end NLAJensenMaximum

end

/-! Polynomial pencil root derivatives and conditional rational inverse branches. -/

noncomputable section

namespace NLAPencilDerivative

open Filter
open scoped Topology

theorem root_branch_value_at_zero (p q : Polynomial ℂ) (φ : ℂ → ℂ) (lam : ℂ)
    (hφ0 : φ 0 = lam)
    (hEq : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (φ t) = t * q.eval (φ t)) :
    p.eval lam = 0 := by
  have hb : p.eval (φ 0) = (0 : ℂ) * q.eval (φ 0) := hEq.self_of_nhds
  simpa only [hφ0, zero_mul] using hb

/-- Differentiating the actual local root identity gives p'(lambda)*phi'(0)=q(lambda),
without dividing by q(lambda) or excluding a stationary branch. -/
theorem root_branch_derivative_identity (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d lam : ℂ)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hEq : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (φ t) = t * q.eval (φ t)) :
    p.derivative.eval lam * d = q.eval lam := by
  have hp := (p.hasDerivAt (φ 0)).comp 0 hφ
  have hq := (q.hasDerivAt (φ 0)).comp 0 hφ
  have hright : HasDerivAt (fun t : ℂ => t * q.eval (φ t)) (q.eval lam) 0 := by
    simpa only [hφ0, id_eq, Pi.mul_apply, one_mul, zero_mul, add_zero, Function.comp_apply] using!
      (hasDerivAt_id (0 : ℂ)).mul hq
  have hleft : HasDerivAt (fun t : ℂ => p.eval (φ t)) (p.derivative.eval lam * d) 0 := by
    simpa only [hφ0, Function.comp_apply] using! hp
  exact (hleft.congr_of_eventuallyEq (hEq.mono (fun t ht => ht.symm))).unique hright

/-- Exact derivative of any differentiable local root branch through a simple
root, including the case q(lambda)=0. -/
theorem root_branch_derivative (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d lam : ℂ)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hEq : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (φ t) = t * q.eval (φ t))
    (hp' : p.derivative.eval lam ≠ 0) : d = q.eval lam / p.derivative.eval lam := by
  apply (eq_div_iff hp').2
  simpa only [mul_comm] using root_branch_derivative_identity p q φ d lam hφ hφ0 hEq

theorem root_branch_derivative_zero_iff (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d lam : ℂ)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hEq : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (φ t) = t * q.eval (φ t))
    (hp' : p.derivative.eval lam ≠ 0) : d = 0 ↔ q.eval lam = 0 := by
  rw [root_branch_derivative p q φ d lam hφ hφ0 hEq hp', div_eq_zero_iff]
  simp only [hp', or_false]

/-- A common root gives an actual constant root branch for every parameter. -/
theorem constant_stationary_root_branch (p q : Polynomial ℂ) (lam : ℂ)
    (hp : p.eval lam = 0) (hq : q.eval lam = 0) :
    HasDerivAt (fun _ : ℂ => lam) 0 0 ∧
      ∀ t : ℂ, p.eval lam = t * q.eval lam := by
  exact ⟨hasDerivAt_const 0 lam, fun t => by simp only [hp, hq, mul_zero]⟩

/-- Scalar rational map; every derivative theorem below explicitly guards its
denominator at the point where differentiation is performed. -/
def rationalPencilMap (p q : Polynomial ℂ) (z : ℂ) : ℂ := p.eval z / q.eval z

theorem rationalPencilMap_value_at_root (p q : Polynomial ℂ) (lam : ℂ) (hp : p.eval lam = 0) :
    rationalPencilMap p q lam = 0 := by
  simp only [rationalPencilMap, hp, zero_div]

theorem rationalPencilMap_hasDerivAt_root (p q : Polynomial ℂ) (lam : ℂ)
    (hp : p.eval lam = 0) (hq : q.eval lam ≠ 0) :
    HasDerivAt (rationalPencilMap p q) (p.derivative.eval lam / q.eval lam) lam := by
  have hquot := (p.hasDerivAt lam).fun_div (q.hasDerivAt lam) hq
  have hcoeff : (p.derivative.eval lam * q.eval lam - p.eval lam * q.derivative.eval lam) /
      (q.eval lam) ^ 2 = p.derivative.eval lam / q.eval lam := by
    rw [hp, zero_mul, sub_zero]
    field_simp
  exact hquot.congr_deriv hcoeff

theorem rationalPencilMap_derivative_ne_zero (p q : Polynomial ℂ) (lam : ℂ)
    (hp' : p.derivative.eval lam ≠ 0) (hq : q.eval lam ≠ 0) :
    p.derivative.eval lam / q.eval lam ≠ 0 := div_ne_zero hp' hq

/-- A supplied differentiable inverse branch has the reciprocal derivative.
Its existence, centre and local inverse identity are explicit hypotheses. -/
theorem inverse_branch_derivative (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d lam : ℂ)
    (hp : p.eval lam = 0) (hq : q.eval lam ≠ 0) (hp' : p.derivative.eval lam ≠ 0)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hInv : ∀ᶠ t in 𝓝 (0 : ℂ), rationalPencilMap p q (φ t) = t) :
    d = q.eval lam / p.derivative.eval lam := by
  have hchain := (rationalPencilMap_hasDerivAt_root p q lam hp hq).comp_of_eq 0 hφ hφ0.symm
  have hid : HasDerivAt (fun t => rationalPencilMap p q (φ t)) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hInv
  have hprod : (p.derivative.eval lam / q.eval lam) * d = 1 := hchain.unique hid
  field_simp [hq] at hprod
  apply (eq_div_iff hp').2
  simpa only [mul_comm] using hprod

theorem inverse_branch_hasDerivAt (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d lam : ℂ)
    (hp : p.eval lam = 0) (hq : q.eval lam ≠ 0) (hp' : p.derivative.eval lam ≠ 0)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hInv : ∀ᶠ t in 𝓝 (0 : ℂ), rationalPencilMap p q (φ t) = t) :
    HasDerivAt φ (q.eval lam / p.derivative.eval lam) 0 := by
  exact hφ.congr_deriv (inverse_branch_derivative p q φ d lam hp hq hp' hφ hφ0 hInv)

theorem common_factor_root (p q common : Polynomial ℂ) (lam : ℂ)
    (hp : common ∣ p) (hq : common ∣ q) (hroot : common.eval lam = 0) :
    p.eval lam = 0 ∧ q.eval lam = 0 := by
  exact ⟨Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hp hroot,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hq hroot⟩

theorem common_factor_root_pencil (p q common : Polynomial ℂ) (lam t : ℂ)
    (hp : common ∣ p) (hq : common ∣ q) (hroot : common.eval lam = 0) :
    (p - Polynomial.C t * q).eval lam = 0 := by
  obtain ⟨hp0, hq0⟩ := common_factor_root p q common lam hp hq hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hp0, hq0,
    mul_zero, sub_zero]

theorem common_factor_branch_derivative_zero (p q common : Polynomial ℂ)
    (φ : ℂ → ℂ) (d lam : ℂ) (hp : common ∣ p) (hq : common ∣ q)
    (hroot : common.eval lam = 0) (hp' : p.derivative.eval lam ≠ 0)
    (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = lam)
    (hEq : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (φ t) = t * q.eval (φ t)) : d = 0 := by
  rw [root_branch_derivative p q φ d lam hφ hφ0 hEq hp',
    (common_factor_root p q common lam hp hq hroot).2, zero_div]

end NLAPencilDerivative

end

/-! Exact Euclidean operator-norm root bounds and nearest-eigenvalue gaps. -/

noncomputable section

namespace NLASpectralBounds

open Set
open scoped Matrix.Norms.L2Operator

/-- This equality fixes the meaning of every square-matrix norm in this file:
it is the operator norm on Euclidean space, not a norm of a function of entries. -/
theorem matrix_norm_eq_euclidean_operator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    ‖B‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B‖ := Matrix.cstar_norm_def B

/-- The weak inequality also covers the empty-dimensional zero algebra, so no
hidden Nonempty index premise is needed for the spectral estimate. -/
theorem matrix_one_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem charpoly_root_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (lam : ℂ) (hroot : B.charpoly.IsRoot lam) :
    lam ∈ spectrum ℂ B := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot

theorem spectrum_norm_le_matrix_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (lam : ℂ) (hlam : lam ∈ spectrum ℂ B) : ‖lam‖ ≤ ‖B‖ := by
  calc
    ‖lam‖ ≤ ‖B‖ * ‖(1 : Matrix ι ι ℂ)‖ := spectrum.norm_le_norm_mul_of_mem hlam
    _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left matrix_one_norm_le_one (norm_nonneg B)
    _ = ‖B‖ := mul_one _

theorem charpoly_root_norm_le_matrix_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (lam : ℂ) (hroot : B.charpoly.IsRoot lam) : ‖lam‖ ≤ ‖B‖ :=
  spectrum_norm_le_matrix_norm B lam (charpoly_root_mem_spectrum B lam hroot)

theorem charpoly_roots_distance_le_twice_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (lam mu : ℂ) (hlam : B.charpoly.IsRoot lam) (hmu : B.charpoly.IsRoot mu) :
    ‖lam - mu‖ ≤ 2 * ‖B‖ := by
  calc
    ‖lam - mu‖ ≤ ‖lam‖ + ‖mu‖ := norm_sub_le _ _
    _ ≤ ‖B‖ + ‖B‖ := add_le_add
      (charpoly_root_norm_le_matrix_norm B lam hlam) (charpoly_root_norm_le_matrix_norm B mu hmu)
    _ = 2 * ‖B‖ := (two_mul _).symm

theorem charpoly_roots_distance_lt_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : ‖B‖ < 2) (lam mu : ℂ)
    (hlam : B.charpoly.IsRoot lam) (hmu : B.charpoly.IsRoot mu) : ‖lam - mu‖ < 4 := by
  exact (charpoly_roots_distance_le_twice_norm B lam mu hlam hmu).trans_lt
    (by nlinarith)

def nearestDistances {ι : Type*} (eigenvals : ι → ℂ) (i : ι) : Set ℝ :=
  {r | ∃ j, j ≠ i ∧ r = ‖eigenvals i - eigenvals j‖}

/-- The source's minimum over the other indexed eigenvalues, written as a real
infimum. Positive attained-minimum theorems explicitly supply another index. -/
def nearestGap {ι : Type*} (eigenvals : ι → ℂ) (i : ι) : ℝ :=
  sInf (nearestDistances eigenvals i)

theorem nearestDistances_finite {ι : Type*} [Fintype ι] (eigenvals : ι → ℂ) (i : ι) :
    (nearestDistances eigenvals i).Finite := by
  apply (Set.finite_range (fun j => ‖eigenvals i - eigenvals j‖)).subset
  rintro r ⟨j, hji, rfl⟩
  exact ⟨j, rfl⟩

theorem nearestDistances_nonempty {ι : Type*} (eigenvals : ι → ℂ) (i : ι)
    (hother : ∃ j, j ≠ i) : (nearestDistances eigenvals i).Nonempty := by
  obtain ⟨j, hji⟩ := hother
  exact ⟨‖eigenvals i - eigenvals j‖, j, hji, rfl⟩

theorem nearestGap_positive_attained_minimum {ι : Type*} [Fintype ι]
    (eigenvals : ι → ℂ) (hinj : Function.Injective eigenvals) (i : ι)
    (hother : ∃ j, j ≠ i) :
    0 < nearestGap eigenvals i ∧
      (∃ j, j ≠ i ∧ nearestGap eigenvals i = ‖eigenvals i - eigenvals j‖) ∧
      ∀ j, j ≠ i → nearestGap eigenvals i ≤ ‖eigenvals i - eigenvals j‖ := by
  have hfin := nearestDistances_finite eigenvals i
  have hne := nearestDistances_nonempty eigenvals i hother
  obtain ⟨j, hji, hmin⟩ := hne.csInf_mem hfin
  have hgap : nearestGap eigenvals i = ‖eigenvals i - eigenvals j‖ := hmin
  refine ⟨?_, ⟨j, hji, hgap⟩, ?_⟩
  · rw [hgap]
    apply norm_pos_iff.mpr
    intro hz
    exact hji (hinj (sub_eq_zero.mp hz)).symm
  · intro k hki
    exact csInf_le hfin.bddBelow ⟨k, hki, rfl⟩

theorem fin_has_other_index {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact exists_ne i

/-- Source prelude: a simple indexed spectrum in dimension at least two has
positive nearest gaps, each below four when the Euclidean operator norm is <2. -/
theorem nearestGap_positive_lt_four {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : ‖B‖ < 2) (eigenvals : Fin n → ℂ) (hinj : Function.Injective eigenvals)
    (hroots : ∀ i, B.charpoly.IsRoot (eigenvals i)) (i : Fin n) :
    0 < nearestGap eigenvals i ∧ nearestGap eigenvals i < 4 ∧
      (∃ j, j ≠ i ∧ nearestGap eigenvals i = ‖eigenvals i - eigenvals j‖) ∧
      ∀ j, j ≠ i → nearestGap eigenvals i ≤ ‖eigenvals i - eigenvals j‖ := by
  obtain ⟨hpos, ⟨j, hji, heq⟩, hmin⟩ := nearestGap_positive_attained_minimum
    eigenvals hinj i (fin_has_other_index hn i)
  refine ⟨hpos, ?_, ⟨j, hji, heq⟩, hmin⟩
  rw [heq]
  exact charpoly_roots_distance_lt_four B hB _ _ (hroots i) (hroots j)

end NLASpectralBounds

end

/-! Exact spectral resolvent, projector numerator and stationary root identification. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators

noncomputable def basisResolvent {n : ℕ} (X W : CMatrix n) (eigenvals : Fin n → ℂ) (z : ℂ) : CMatrix n :=
  X * Matrix.diagonal (fun i => (z - eigenvals i)⁻¹) * W

noncomputable def pencilProjectorOverlap {n : ℕ} (X W : CMatrix n) (u v : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ r, star (v r) * (Matrix.mulVec (basisProjector X W i) u) r

theorem scalar_sub_diagonalized {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hB : B = X * Matrix.diagonal eigenvals * W) (z : ℂ) :
    Matrix.scalar (Fin n) z - B = X * Matrix.diagonal (fun i => z - eigenvals i) * W := by
  have hD : Matrix.diagonal (fun i => z - eigenvals i) =
      Matrix.diagonal (fun _ : Fin n => z) - Matrix.diagonal eigenvals := (Matrix.diagonal_sub _ _).symm
  rw [hD, Matrix.mul_sub, Matrix.sub_mul, ← hB]
  congr 1
  rw [← Matrix.smul_eq_mul_diagonal, Matrix.smul_mul, hXW]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]

theorem basisResolvent_right_inverse {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (z : ℂ) (hz : ∀ i, z ≠ eigenvals i) :
    (Matrix.scalar (Fin n) z - B) * basisResolvent X W eigenvals z = 1 := by
  let D := Matrix.diagonal (fun i => z - eigenvals i)
  let I := Matrix.diagonal (fun i => (z - eigenvals i)⁻¹)
  have hDI : D * I = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply, Matrix.one_apply, sub_ne_zero.mpr (hz i)]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hCancel : W * (X * I * W) = I * W := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWX, Matrix.one_mul]
  rw [scalar_sub_diagonalized B X W eigenvals hXW hB, basisResolvent]
  change (X * D * W) * (X * I * W) = 1
  calc
    (X * D * W) * (X * I * W) = (X * D) * (W * (X * I * W)) := Matrix.mul_assoc _ _ _
    _ = (X * D) * (I * W) := by rw [hCancel]
    _ = X * (D * I) * W := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDI, Matrix.mul_one, hXW]

theorem inverse_scalar_sub_diagonalized {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (z : ℂ) (hz : ∀ i, z ≠ eigenvals i) :
    (Matrix.scalar (Fin n) z - B)⁻¹ = basisResolvent X W eigenvals z := by
  exact Matrix.inv_eq_right_inv (basisResolvent_right_inverse B X W eigenvals hXW hWX hB z hz)

theorem basisResolvent_eq_projector_sum {n : ℕ} (X W : CMatrix n) (eigenvals : Fin n → ℂ) (z : ℂ) :
    basisResolvent X W eigenvals z = ∑ i, (z - eigenvals i)⁻¹ • basisProjector X W i := by
  ext r c
  change ((X * Matrix.diagonal (fun i => (z - eigenvals i)⁻¹)) * W) r c = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply,
    Matrix.smul_apply, basisProjector_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem basisResolvent_overlap {n : ℕ} (X W : CMatrix n) (eigenvals : Fin n → ℂ) (z : ℂ)
    (u v : Fin n → ℂ) :
    (∑ r, star (v r) * (Matrix.mulVec (basisResolvent X W eigenvals z) u) r) =
      ∑ i, pencilProjectorOverlap X W u v i / (z - eigenvals i) := by
  rw [basisResolvent_eq_projector_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, pencilProjectorOverlap, div_eq_mul_inv]
  have hFubini (f : Fin n → Fin n → Fin n → ℂ) :
      (∑ r, ∑ c, ∑ i, f r c i) = ∑ i, ∑ r, ∑ c, f r c i := by
    calc
      _ = ∑ r, ∑ i, ∑ c, f r c i := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hFubini]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem pencilProjectorOverlap_eq_overlap {n : ℕ} (X W : CMatrix n) (u v : Fin n → ℂ) (i : Fin n) :
    pencilProjectorOverlap X W u v i = projectorOverlap (basisProjector X W i) u v := by
  simp [pencilProjectorOverlap, projectorOverlap, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

noncomputable def projectorPencilNumerator {n : ℕ} (X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (u v : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.C (pencilProjectorOverlap X W u v i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (eigenvals j))

theorem rankOnePencilCoefficient_eval_resolvent {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ)
    (z : ℂ) (hz : B.charpoly.eval z ≠ 0) :
    (rankOnePencilCoefficient B u v).eval z = B.charpoly.eval z *
      ∑ r, star (v r) * (Matrix.mulVec (Matrix.scalar (Fin n) z - B)⁻¹ u) r := by
  have h := charpoly_rankOne_evaluated B u v 1 z hz
  simp only [one_smul, one_mul] at h
  simp only [rankOnePencilCoefficient, Polynomial.eval_sub]
  rw [h]
  ring

/-- The coefficient polynomial is the projector-weighted product with one root
omitted. This identifies the algebraic rational pencil with the actual basis
projectors, including repeated eigenvalues before simplicity is assumed. -/
theorem rankOnePencilCoefficient_eq_projectorNumerator {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (u v : Fin n → ℂ) :
    rankOnePencilCoefficient B u v = projectorPencilNumerator X W eigenvals u v := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hInfinite : Set.Infinite {z : ℂ | B.charpoly.eval z ≠ 0} := by
    apply (Polynomial.finite_setOfPred_isRoot B.charpoly_monic.ne_zero).infinite_compl.mono
    intro z hz
    exact hz
  apply hInfinite.mono
  intro z hz
  have hAvoid : ∀ i, z ≠ eigenvals i := by
    intro i he
    apply hz
    rw [he]
    exact (isRoot_of_diagonalization_iff B X W eigenvals hWX hB _).mpr ⟨i, rfl⟩
  have hEval : B.charpoly.eval z = ∏ j, (z - eigenvals j) := by
    rw [charpoly_of_diagonalization B X W eigenvals hWX hB]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  change (rankOnePencilCoefficient B u v).eval z = _
  rw [rankOnePencilCoefficient_eval_resolvent B u v z hz,
    inverse_scalar_sub_diagonalized B X W eigenvals hXW hWX hB z hAvoid, basisResolvent_overlap, hEval]
  simp only [projectorPencilNumerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hProd := Finset.prod_erase_mul (Finset.univ : Finset (Fin n)) (fun j => z - eigenvals j)
    (Finset.mem_univ i)
  rw [← hProd]
  field_simp [sub_ne_zero.mpr (hAvoid i)]

theorem projectorPencilNumerator_eval_eigenvalue {n : ℕ} (X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (u v : Fin n → ℂ) (i : Fin n) :
    (projectorPencilNumerator X W eigenvals u v).eval (eigenvals i) =
      pencilProjectorOverlap X W u v i * ∏ j ∈ Finset.univ.erase i, (eigenvals i - eigenvals j) := by
  simp only [projectorPencilNumerator, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j := by simp [Ne.symm hji]
    have hZero : (∏ k ∈ (Finset.univ : Finset (Fin n)).erase j, (eigenvals i - eigenvals k)) = 0 :=
      Finset.prod_eq_zero hi (by simp)
    rw [hZero, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

theorem charpoly_derivative_eval_eigenvalue {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W) (i : Fin n) :
    B.charpoly.derivative.eval (eigenvals i) = ∏ j ∈ Finset.univ.erase i, (eigenvals i - eigenvals j) := by
  rw [charpoly_of_diagonalization B X W eigenvals hWX hB, Polynomial.derivative_prod_finset]
  simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j := by simp [Ne.symm hji]
    exact Finset.prod_eq_zero hi (by simp)
  · intro h
    exact False.elim (h (Finset.mem_univ i))

theorem charpoly_derivative_eval_eigenvalue_ne_zero {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (i : Fin n) :
    B.charpoly.derivative.eval (eigenvals i) ≠ 0 := by
  rw [charpoly_derivative_eval_eigenvalue B X W eigenvals hWX hB i]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  exact (Finset.mem_erase.mp hj).1 (hSimple he).symm

theorem rankOnePencilCoefficient_eval_eigenvalue {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (u v : Fin n → ℂ) (i : Fin n) :
    (rankOnePencilCoefficient B u v).eval (eigenvals i) =
      projectorOverlap (basisProjector X W i) u v * B.charpoly.derivative.eval (eigenvals i) := by
  rw [rankOnePencilCoefficient_eq_projectorNumerator B X W eigenvals hXW hWX hB u v,
    projectorPencilNumerator_eval_eigenvalue, charpoly_derivative_eval_eigenvalue B X W eigenvals hWX hB,
    pencilProjectorOverlap_eq_overlap]

theorem rankOnePencilCoefficient_div_derivative {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) :
    (rankOnePencilCoefficient B u v).eval (eigenvals i) / B.charpoly.derivative.eval (eigenvals i) =
      projectorOverlap (basisProjector X W i) u v := by
  rw [rankOnePencilCoefficient_eval_eigenvalue B X W eigenvals hXW hWX hB u v i]
  exact mul_div_cancel_right₀ _ (charpoly_derivative_eval_eigenvalue_ne_zero B X W eigenvals hWX hB hSimple i)

theorem rankOnePencilCoefficient_root_iff_overlap_zero {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) :
    (rankOnePencilCoefficient B u v).eval (eigenvals i) = 0 ↔
      projectorOverlap (basisProjector X W i) u v = 0 := by
  rw [rankOnePencilCoefficient_eval_eigenvalue B X W eigenvals hXW hWX hB u v i]
  simp [charpoly_derivative_eval_eigenvalue_ne_zero B X W eigenvals hWX hB hSimple i]

theorem rankOnePencilCoefficient_zero_iff_overlaps_zero {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) :
    rankOnePencilCoefficient B u v = 0 ↔ ∀ i, projectorOverlap (basisProjector X W i) u v = 0 := by
  constructor
  · intro hq i
    exact (rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals hXW hWX hB hSimple u v i).mp
      (by simp [hq])
  · intro hOverlaps
    rw [rankOnePencilCoefficient_eq_projectorNumerator B X W eigenvals hXW hWX hB u v]
    unfold projectorPencilNumerator
    apply Finset.sum_eq_zero
    intro i _
    rw [pencilProjectorOverlap_eq_overlap, hOverlaps i]
    simp

theorem rankOne_pencil_base_eigenvalue_root_iff {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    (B + t • outerProduct u v).charpoly.IsRoot (eigenvals i) ↔
      t = 0 ∨ projectorOverlap (basisProjector X W i) u v = 0 := by
  have hRoot : B.charpoly.eval (eigenvals i) = 0 :=
    (isRoot_of_diagonalization_iff B X W eigenvals hWX hB _).mpr ⟨i, rfl⟩
  change (B + t • outerProduct u v).charpoly.eval (eigenvals i) = 0 ↔ _
  rw [charpoly_rankOne_affine, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hRoot]
  simp only [zero_sub, neg_eq_zero, mul_eq_zero,
    rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals hXW hWX hB hSimple u v i]

theorem zero_overlap_stationary_eigenvalue {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (hZero : projectorOverlap (basisProjector X W i) u v = 0)
    (t : ℂ) : (B + t • outerProduct u v).charpoly.IsRoot (eigenvals i) := by
  exact (rankOne_pencil_base_eigenvalue_root_iff B X W eigenvals hXW hWX hB hSimple u v i t).mpr (Or.inr hZero)

end DeterministicSpectralRegularisation

/-! Computed least dyadic scale and actual normalized direction words. -/

namespace DeterministicSpectralRegularisation

noncomputable def computedDyadicReadyFrom (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 1 1) 3 1) 4 2) 5 0}

theorem computedDyadicScale_length : dyadicScaleProgram.length = 9 := by rfl

theorem computedDyadicScale_setup_from (s : MachineState) (hpc : s.pc = 0) :
    execute dyadicScaleProgram 4 s = some (computedDyadicReadyFrom s) := by
  simp [execute, step, dyadicScaleProgram, hpc, computedDyadicReadyFrom]

theorem computedDyadicScale_index_writes : programIndexWritesBelow dyadicScaleProgram 6 := by
  unfold programIndexWritesBelow
  decide

/-- The existing least-dyadic loop now accepts arbitrary caller data and indices.
The exact source execution count is retained, and all indices at least6 are framed. -/
theorem computedDyadicScale_correct_from (n : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hn : s.indices 0 = n) (hPositive : 1 ≤ n) :
    ∃ (k : ℕ) (final : MachineState),
      execute dyadicScaleProgram (4 * k + 6) s = some final ∧ Halted dyadicScaleProgram final ∧
      final.indices 0 = n ∧ final.indices 1 = 2 ^ k ∧ final.indices 5 = k ∧
      final.indices 2 = (2 ^ k) ^ 2 ∧ n ≤ (2 ^ k) ^ 2 ∧
      (∀ j < k, (2 ^ j) ^ 2 < n) ∧ k ≤ n ∧ 2 ^ k ≤ 2 * n ∧
      4 * k + 6 ≤ 4 * n + 6 ∧ final.registers = s.registers ∧ final.memory = s.memory ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) := by
  obtain ⟨k, hLarge, hMinimal, hScale⟩ := exists_least_squared_dyadic n hPositive
  obtain ⟨final, he, hh, hCount, hValue, hExponent, hSquare, hRegisters, hMemory⟩ :=
    dyadicScaleProgram_loop k 0 n (computedDyadicReadyFrom s) rfl
      (by simpa [computedDyadicReadyFrom] using hn)
      (by simp [computedDyadicReadyFrom]) (by simp [computedDyadicReadyFrom])
      (by simp [computedDyadicReadyFrom]) (by simp [computedDyadicReadyFrom])
      (by simpa using hLarge) (by simpa using hMinimal)
  have hExec : execute dyadicScaleProgram (4 * k + 6) s = some final := by
    rw [show 4 * k + 6 = 4 + (4 * k + 2) by omega, execute_add,
      computedDyadicScale_setup_from s hpc, Option.bind_some]
    exact he
  have hk : k ≤ n := least_squared_dyadic_exponent_le n k hMinimal
  refine ⟨k, final, hExec, hh, hCount, ?_, ?_, ?_, hLarge, hMinimal, hk, hScale,
    by omega, ?_, ?_, ?_⟩
  · simpa using hValue
  · simpa using hExponent
  · simpa using hSquare
  · simpa [computedDyadicReadyFrom] using hRegisters
  · simpa [computedDyadicReadyFrom] using hMemory
  · exact execute_keeps_large_indices dyadicScaleProgram 6 (4 * k + 6) s final
      computedDyadicScale_index_writes hExec

theorem computedDyadicScale_in_caller (before after : Program) (stop : Instruction)
    (n : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hn : s.indices 0 = n) (hPositive : 1 ≤ n) :
    ∃ (k : ℕ) (final : MachineState),
      execute (embedProgram before dyadicScaleProgram after stop) (4 * k + 6) s = some final ∧
      (embedProgram before dyadicScaleProgram after stop)[final.pc]? = some stop ∧
      final.indices 0 = n ∧ final.indices 1 = 2 ^ k ∧ final.indices 5 = k ∧
      final.indices 2 = (2 ^ k) ^ 2 ∧ n ≤ (2 ^ k) ^ 2 ∧
      (∀ j < k, (2 ^ j) ^ 2 < n) ∧ k ≤ n ∧ 2 ^ k ≤ 2 * n ∧
      4 * k + 6 ≤ 4 * n + 6 ∧ final.registers = s.registers ∧ final.memory = s.memory ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨k, final, he, hh, hCount, hValue, hExponent, hSquare, hLarge, hMinimal,
      hk, hScale, hCost, hRegisters, hMemory, hIndices⟩ :=
    computedDyadicScale_correct_from n initial rfl hn hPositive
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨k, relocateState before.length final, ?_, ?_, hCount, hValue, hExponent,
    hSquare, hLarge, hMinimal, hk, hScale, hCost, hRegisters, hMemory, hIndices⟩
  · simpa only [hStart] using embedProgram_execute before dyadicScaleProgram after stop (4 * k + 6) initial final he
  · exact embedProgram_halt_target before dyadicScaleProgram after stop final hh


def computedDyadicScaleCode : Program :=
  dyadicScaleProgram.map (relocateInstruction 0 (.indexLiteral 6 0 9))

def computedDyadicSaveCode : Program := [.indexAdd 18 1 6 10]

def computedDyadicDirectionPrefix : Program := computedDyadicScaleCode ++ computedDyadicSaveCode

/-- Computes the least squared dyadic scale, saves it, and normalizes real words.
Only one real output word per coordinate is materialized. -/
def computedDyadicDirectionProgram : Program := computedDyadicDirectionPrefix ++
  directionByDyadicProgram.map (relocateInstruction 10 .halt)

theorem computedDyadicDirection_lengths :
    computedDyadicScaleCode.length = 9 ∧ computedDyadicDirectionPrefix.length = 10 ∧
      computedDyadicDirectionProgram.length = 26 := by
  simp [computedDyadicScaleCode, computedDyadicSaveCode, computedDyadicDirectionPrefix,
    computedDyadicDirectionProgram, computedDyadicScale_length, directionByDyadicProgram,
    directionScaleProgram_length]

theorem computedDyadicDirection_scale :
    computedDyadicDirectionProgram = embedProgram [] dyadicScaleProgram
      (computedDyadicSaveCode ++ directionByDyadicProgram.map (relocateInstruction 10 .halt))
      (.indexLiteral 6 0 9) := by
  simp only [computedDyadicDirectionProgram, computedDyadicDirectionPrefix,
    computedDyadicScaleCode, embedProgram, List.length_nil, List.nil_append, List.append_assoc]

theorem computedDyadicDirection_normalize :
    computedDyadicDirectionProgram = embedProgram computedDyadicDirectionPrefix
      directionByDyadicProgram [] .halt := by
  simp only [computedDyadicDirectionProgram, embedProgram,
    computedDyadicDirection_lengths.2.1, List.append_nil]

structure ComputedDyadicWords (count source destination scale : ℕ)
    (initial final : MachineState) : Prop where
  words : ∀ j < count, final.memory (destination + j) = initial.memory (source + j) / ((2 * scale : ℕ) : ℝ)
  outside : ∀ k, k < destination ∨ destination + count ≤ k → final.memory k = initial.memory k
  input : ∀ j < count, final.memory (source + j) = initial.memory (source + j)
  count : final.indices 0 = count
  scaleValue : final.indices 18 = scale
  denominator : final.indices 17 = 2 * scale
  indices : ∀ r, 7 ≤ r → r ≠ 17 → r ≠ 18 → final.indices r = initial.indices r
  realDenominator : final.registers 9 = ((2 * scale : ℕ) : ℝ)
  registers : ∀ r, r ≠ 8 → r ≠ 9 → final.registers r = initial.registers r

/-- No scale oracle or zero-filled spare-register assumption is used. The least
scale is computed before the charged denominator setup and wordwise division. -/
theorem computedDyadicDirectionProgram_correct (n source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = n) (hn : 1 ≤ n)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : source + n ≤ destination ∨ destination + n ≤ source) :
    ∃ (k t : ℕ) (final : MachineState),
      execute computedDyadicDirectionProgram t s = some final ∧ Halted computedDyadicDirectionProgram final ∧
      ComputedDyadicWords n source destination (2 ^ k) s final ∧ n ≤ (2 ^ k) ^ 2 ∧
      (∀ j < k, (2 ^ j) ^ 2 < n) ∧ k ≤ n ∧ 2 ^ k ≤ 2 * n ∧
      t ≤ 7 * n + 4 * k + 17 := by
  obtain ⟨k, scaled, heScale, hatScale, hScaledCount, hScale, hExponent, hSquare,
      hLarge, hMinimal, hk, hScaleBound, hScaleCost, hRegisters, hMemory, hIndices⟩ :=
    computedDyadicScale_in_caller []
      (computedDyadicSaveCode ++ directionByDyadicProgram.map (relocateInstruction 10 .halt))
      (.indexLiteral 6 0 9) n s hpc hCount hn
  rw [← computedDyadicDirection_scale] at heScale hatScale
  let cleared : MachineState := {scaled with pc := 9, indices := Function.update scaled.indices 6 0}
  have heClear : execute computedDyadicDirectionProgram 1 scaled = some cleared := by
    simp [execute, step, hatScale, cleared]
  let ready : MachineState := {cleared with
    pc := 10
    indices := Function.update cleared.indices 18 (2 ^ k)}
  have hSave : computedDyadicDirectionProgram[9]? = some (.indexAdd 18 1 6 10) := by
    rfl
  have heSave : execute computedDyadicDirectionProgram 1 cleared = some ready := by
    simp [execute, step, cleared, ready, hSave, hScale]
  have hReadyCount : ready.indices 0 = n := by simpa [ready, cleared] using hScaledCount
  have hReadyScale : ready.indices 18 = 2 ^ k := by simp [ready]
  have hReadySource : ready.indices 15 = source := by
    simpa [ready, cleared] using (hIndices 15 (by omega)).trans hSource
  have hReadyDestination : ready.indices 16 = destination := by
    simpa [ready, cleared] using (hIndices 16 (by omega)).trans hDestination
  have hReadyMemory : ready.memory = s.memory := hMemory
  have hReadyRegisters : ready.registers = s.registers := hRegisters
  have hReadyIndices : ∀ r, 7 ≤ r → r ≠ 18 → ready.indices r = s.indices r := by
    intro r hr hNe
    simpa [ready, cleared, hNe, show r ≠ 6 by omega] using hIndices r (by omega)
  obtain ⟨t, final, heNormalize, hatNormalize, hWords, hNormalizeCost⟩ :=
    directionScale_in_caller computedDyadicDirectionPrefix [] .halt true n source destination ready
      (by simp [ready, computedDyadicDirection_lengths.2.1]) hReadyCount hReadySource hReadyDestination
      (by simp [directionScaleDenominator, hReadyScale]) hSeparate.symm
  change execute (embedProgram computedDyadicDirectionPrefix directionByDyadicProgram [] .halt) t ready = some final at heNormalize
  change (embedProgram computedDyadicDirectionPrefix directionByDyadicProgram [] .halt)[final.pc]? = some .halt at hatNormalize
  rw [← computedDyadicDirection_normalize] at heNormalize hatNormalize
  have hD : directionScaleDenominator true ready = 2 * 2 ^ k := by simp [directionScaleDenominator, hReadyScale]
  rw [hD] at hWords
  have hResult : ComputedDyadicWords n source destination (2 ^ k) s final := by
    refine ⟨?_, ?_, ?_, hWords.count, ?_, hWords.denominator, ?_, hWords.realDenominator, ?_⟩
    · simpa only [hReadyMemory] using hWords.words
    · simpa only [hReadyMemory] using hWords.outside
    · simpa only [hReadyMemory] using hWords.input
    · exact (hWords.indices 18 (by omega) (by omega)).trans hReadyScale
    · intro r hr h17 h18
      exact (hWords.indices r hr h17).trans (hReadyIndices r hr h18)
    · intro r h8 h9
      exact (hWords.registers r h8 h9).trans (congrFun hReadyRegisters r)
  refine ⟨k, (4 * k + 6) + 1 + 1 + t, final, ?_, hatNormalize, hResult,
    hLarge, hMinimal, hk, hScaleBound, by omega⟩
  exact coordinateExecute_trans _ _ _ _ _ _
    (coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ heScale heClear) heSave) heNormalize


theorem computedDyadicDirection_in_caller (before after : Program) (stop : Instruction)
    (n source destination : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = n) (hn : 1 ≤ n)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : source + n ≤ destination ∨ destination + n ≤ source) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (embedProgram before computedDyadicDirectionProgram after stop) t s = some final ∧
      (embedProgram before computedDyadicDirectionProgram after stop)[final.pc]? = some stop ∧
      ComputedDyadicWords n source destination (2 ^ k) s final ∧ n ≤ (2 ^ k) ^ 2 ∧
      (∀ j < k, (2 ^ j) ^ 2 < n) ∧ k ≤ n ∧ 2 ^ k ≤ 2 * n ∧
      t ≤ 7 * n + 4 * k + 17 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨k, t, final, he, hh, hWords, hLarge, hMinimal, hk, hScale, ht⟩ :=
    computedDyadicDirectionProgram_correct n source destination initial rfl hCount hn hSource hDestination hSeparate
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨k, t, relocateState before.length final, ?_, ?_, ?_, hLarge, hMinimal, hk, hScale, ht⟩
  · simpa only [hStart] using embedProgram_execute before computedDyadicDirectionProgram after stop t initial final he
  · exact embedProgram_halt_target before computedDyadicDirectionProgram after stop final hh
  · rcases hWords with ⟨hw, ho, hi, hc, hs, hd, hm, hr, hf⟩
    exact ⟨hw, ho, hi, hc, hs, hd, hm, hr, hf⟩

theorem computedDyadicWords_signs (n source destination scale : ℕ) (initial final : MachineState)
    (h : ComputedDyadicWords n source destination scale initial final)
    (hSigns : ∀ j < n, initial.memory (source + j) = 1 ∨ initial.memory (source + j) = -1) :
    ∀ j < n,
      (final.memory (destination + j) = 1 / ((2 * scale : ℕ) : ℝ) ∨
        final.memory (destination + j) = -(1 / ((2 * scale : ℕ) : ℝ))) ∧
      ((final.memory (destination + j) : ℂ) = 1 / ((2 * scale : ℕ) : ℂ) ∨
        (final.memory (destination + j) : ℂ) = -(1 / ((2 * scale : ℕ) : ℂ))) := by
  intro j hj
  have hReal : final.memory (destination + j) = 1 / ((2 * scale : ℕ) : ℝ) ∨
      final.memory (destination + j) = -(1 / ((2 * scale : ℕ) : ℝ)) := by
    rw [h.words j hj]
    rcases hSigns j hj with hPos | hNeg
    · exact Or.inl (by rw [hPos])
    · exact Or.inr (by rw [hNeg]; ring)
  exact ⟨hReal, directionReal_signs_complex _ _ hReal⟩

theorem computedDyadicDirection_linear_bound (n k t : ℕ) (hn : 1 ≤ n) (hk : k ≤ n)
    (ht : t ≤ 7 * n + 4 * k + 17) : t ≤ 11 * n + 17 ∧ t ≤ 28 * n := by
  constructor <;> omega

/-- Exact signs normalized by the scale actually computed by the machine.
The complex assertion is an embedding of the real output, not an interleaved
complex-memory representation. -/
theorem computedDyadicDirection_signs_correct (n source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = n) (hn : 1 ≤ n)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : source + n ≤ destination ∨ destination + n ≤ source)
    (hSigns : ∀ j < n, s.memory (source + j) = 1 ∨ s.memory (source + j) = -1) :
    ∃ (k t : ℕ) (final : MachineState),
      execute computedDyadicDirectionProgram t s = some final ∧ Halted computedDyadicDirectionProgram final ∧
      ComputedDyadicWords n source destination (2 ^ k) s final ∧ n ≤ (2 ^ k) ^ 2 ∧
      (∀ j < k, (2 ^ j) ^ 2 < n) ∧ 2 ^ k ≤ 2 * n ∧
      (∀ j < n,
        (final.memory (destination + j) = 1 / ((2 * 2 ^ k : ℕ) : ℝ) ∨
          final.memory (destination + j) = -(1 / ((2 * 2 ^ k : ℕ) : ℝ))) ∧
        ((final.memory (destination + j) : ℂ) = 1 / ((2 * 2 ^ k : ℕ) : ℂ) ∨
          (final.memory (destination + j) : ℂ) = -(1 / ((2 * 2 ^ k : ℕ) : ℂ)))) ∧
      t ≤ 7 * n + 4 * k + 17 ∧ t ≤ 11 * n + 17 ∧ t ≤ 28 * n := by
  obtain ⟨k, t, final, he, hh, hWords, hLarge, hMinimal, hk, hScale, ht⟩ :=
    computedDyadicDirectionProgram_correct n source destination s hpc hCount hn hSource hDestination hSeparate
  exact ⟨k, t, final, he, hh, hWords, hLarge, hMinimal, hScale,
    computedDyadicWords_signs n source destination (2 ^ k) s final hWords hSigns,
    ht, computedDyadicDirection_linear_bound n k t hn hk ht⟩

end DeterministicSpectralRegularisation

/-! Complete two-pass initialized selector with protected sign backups and actual joint retention. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def twoPassLeftBase (m n : ℕ) : ℕ := outerSignBase m n + n
def twoPassRightBase (m n : ℕ) : ℕ := outerSignBase m n + 2 * n

def twoPassPrefix : Program := [
  .indexLiteral 6 10 1,
  .indexMul 15 0 6 2,
  .indexLiteral 6 3 3,
  .indexAdd 15 15 6 4,
  .indexMul 16 0 12 5,
  .indexLiteral 6 2 6,
  .indexMul 16 16 6 7,
  .indexAdd 15 15 16 8,
  .indexAdd 16 15 12 9,
  .indexAdd 17 16 12 10,
  .indexLiteral 6 0 11,
  .indexAdd 18 0 6 12]

def twoPassFirstCode : Program :=
  initialisedSignsProgram.map (relocateInstruction 12 (.indexLiteral 6 0 689))
def twoPassAfterFirst : Program := [.indexAdd 0 12 6 690]
def twoPassCopySignsCode : Program :=
  copyWordsProgram.map (relocateInstruction 690 (.indexLiteral 6 0 702))
def twoPassAfterCopySigns : Program := [.indexAdd 0 18 6 703]
def twoPassMaskCode : Program :=
  (rowActionPopulationProgram maskRowProgram).map
    (relocateInstruction 703 (.indexLiteral 6 0 757))
def twoPassRightSetup : Program := [
  .indexLiteral 6 2 758,
  .indexMul 0 18 12 759,
  .indexMul 0 0 6 760,
  .indexLiteral 6 0 761,
  .indexAdd 15 17 6 762,
  .indexLiteral 6 10 763,
  .indexMul 16 18 6 764,
  .indexLiteral 6 3 765,
  .indexAdd 16 16 6 766]
def twoPassCopyRightCode : Program :=
  copyWordsProgram.map (relocateInstruction 766 (.indexLiteral 6 0 778))
def twoPassAfterCopyRight : Program := [.indexAdd 0 18 6 779]
def twoPassSecondCode : Program :=
  initialisedSignsProgram.map (relocateInstruction 779 .halt)

def twoPassBeforeCopySigns : Program := twoPassPrefix ++ twoPassFirstCode ++ twoPassAfterFirst
def twoPassBeforeMask : Program := twoPassBeforeCopySigns ++ twoPassCopySignsCode ++ twoPassAfterCopySigns
def twoPassBeforeCopyRight : Program := twoPassBeforeMask ++ twoPassMaskCode ++ twoPassRightSetup
def twoPassBeforeSecond : Program := twoPassBeforeCopyRight ++ twoPassCopyRightCode ++ twoPassAfterCopyRight
def twoPassSignsProgram : Program := twoPassBeforeSecond ++ twoPassSecondCode

def twoPassTailCopyRight : Program := twoPassAfterCopyRight ++ twoPassSecondCode
def twoPassTailMask : Program := twoPassRightSetup ++ twoPassCopyRightCode ++ twoPassTailCopyRight
def twoPassTailCopySigns : Program := twoPassAfterCopySigns ++ twoPassMaskCode ++ twoPassTailMask
def twoPassTailFirst : Program := twoPassAfterFirst ++ twoPassCopySignsCode ++ twoPassTailCopySigns

theorem twoPass_context_lengths :
    twoPassPrefix.length = 12 ∧ twoPassBeforeCopySigns.length = 690 ∧
    twoPassBeforeMask.length = 703 ∧ twoPassBeforeCopyRight.length = 766 ∧
    twoPassBeforeSecond.length = 779 ∧ twoPassSignsProgram.length = 1456 := by
  simp [twoPassPrefix, twoPassBeforeCopySigns, twoPassFirstCode, twoPassAfterFirst,
    twoPassBeforeMask, twoPassCopySignsCode, twoPassAfterCopySigns, twoPassBeforeCopyRight,
    twoPassMaskCode, twoPassRightSetup, twoPassBeforeSecond, twoPassCopyRightCode,
    twoPassAfterCopyRight, twoPassSignsProgram, twoPassSecondCode,
    initialisedSigns_context_lengths.2, copyWordsProgram_length,
    rowActionPopulationProgram_length, maskRowProgram_length]

theorem twoPassSignsProgram_first :
    twoPassSignsProgram = embedProgram twoPassPrefix initialisedSignsProgram
      twoPassTailFirst (.indexLiteral 6 0 689) := by
  simp only [twoPassSignsProgram, twoPassBeforeSecond, twoPassBeforeCopyRight,
    twoPassBeforeMask, twoPassBeforeCopySigns, twoPassTailFirst, twoPassTailCopySigns,
    twoPassTailMask, twoPassTailCopyRight, embedProgram, twoPassFirstCode,
    twoPass_context_lengths.1, List.append_assoc]

theorem twoPassSignsProgram_copy_signs :
    twoPassSignsProgram = embedProgram twoPassBeforeCopySigns copyWordsProgram
      twoPassTailCopySigns (.indexLiteral 6 0 702) := by
  simp only [twoPassSignsProgram, twoPassBeforeSecond, twoPassBeforeCopyRight,
    twoPassBeforeMask, twoPassTailCopySigns, twoPassTailMask, twoPassTailCopyRight,
    embedProgram, twoPassCopySignsCode, twoPass_context_lengths.2.1, List.append_assoc]

theorem twoPassSignsProgram_mask :
    twoPassSignsProgram = embedProgram twoPassBeforeMask
      (rowActionPopulationProgram maskRowProgram) twoPassTailMask (.indexLiteral 6 0 757) := by
  simp only [twoPassSignsProgram, twoPassBeforeSecond, twoPassBeforeCopyRight,
    twoPassTailMask, twoPassTailCopyRight, embedProgram, twoPassMaskCode,
    twoPass_context_lengths.2.2.1, List.append_assoc]

theorem twoPassSignsProgram_copy_right :
    twoPassSignsProgram = embedProgram twoPassBeforeCopyRight copyWordsProgram
      twoPassTailCopyRight (.indexLiteral 6 0 778) := by
  simp only [twoPassSignsProgram, twoPassBeforeSecond, twoPassTailCopyRight,
    embedProgram, twoPassCopyRightCode, twoPass_context_lengths.2.2.2.1, List.append_assoc]

theorem twoPassSignsProgram_second :
    twoPassSignsProgram = embedProgram twoPassBeforeSecond initialisedSignsProgram [] .halt := by
  simp only [twoPassSignsProgram, embedProgram, twoPassSecondCode,
    twoPass_context_lengths.2.2.2.2.1, List.append_nil]

theorem twoPassSignsProgram_prefix (j : ℕ) (hj : j < 12) :
    twoPassSignsProgram[j]? = twoPassPrefix[j]? := by
  rw [twoPassSignsProgram_first]
  simp only [embedProgram, List.append_assoc]
  exact List.getElem?_append_left (by simpa only [twoPass_context_lengths.1] using hj)

theorem twoPassSignsProgram_after_first :
    twoPassSignsProgram[689]? = some (.indexAdd 0 12 6 690) := by rfl
theorem twoPassSignsProgram_after_copy_signs :
    twoPassSignsProgram[702]? = some (.indexAdd 0 18 6 703) := by rfl
theorem twoPassSignsProgram_right_setup (j : ℕ) (hj : j < 9) :
    twoPassSignsProgram[757 + j]? = twoPassRightSetup[j]? := by
  interval_cases j <;> rfl
theorem twoPassSignsProgram_after_copy_right :
    twoPassSignsProgram[778]? = some (.indexAdd 0 18 6 779) := by rfl

noncomputable def twoPassReady (s : MachineState) (m n : ℕ) : MachineState :=
  {s with pc := 12, indices := Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 6 0) 15 (outerSignBase m n))
      16 (twoPassLeftBase m n)) 17 (twoPassRightBase m n)) 18 m}

theorem twoPassSignsProgram_setup (s : MachineState) (m n : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute twoPassSignsProgram 12 s = some (twoPassReady s m n) := by
  have hp0 := twoPassSignsProgram_prefix 0 (by omega)
  have hp1 := twoPassSignsProgram_prefix 1 (by omega)
  have hp2 := twoPassSignsProgram_prefix 2 (by omega)
  have hp3 := twoPassSignsProgram_prefix 3 (by omega)
  have hp4 := twoPassSignsProgram_prefix 4 (by omega)
  have hp5 := twoPassSignsProgram_prefix 5 (by omega)
  have hp6 := twoPassSignsProgram_prefix 6 (by omega)
  have hp7 := twoPassSignsProgram_prefix 7 (by omega)
  have hp8 := twoPassSignsProgram_prefix 8 (by omega)
  have hp9 := twoPassSignsProgram_prefix 9 (by omega)
  have hp10 := twoPassSignsProgram_prefix 10 (by omega)
  have hp11 := twoPassSignsProgram_prefix 11 (by omega)
  simp [execute, step, hpc, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9,
    hp10, hp11, twoPassPrefix, hm, hn, twoPassReady, outerCoefficientBase,
    outerSignBase, twoPassLeftBase, twoPassRightBase,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all <;> omega

noncomputable def twoPassCopySignsReady (s : MachineState) (n : ℕ) : MachineState :=
  {s with pc := 690, indices := Function.update (Function.update s.indices 6 0) 0 n}

theorem twoPassSignsProgram_prepare_copy_signs (s : MachineState) (n : ℕ)
    (hat : twoPassSignsProgram[s.pc]? = some (.indexLiteral 6 0 689))
    (hn : s.indices 12 = n) :
    execute twoPassSignsProgram 2 s = some (twoPassCopySignsReady s n) := by
  simp [execute, step, hat, twoPassSignsProgram_after_first, hn, twoPassCopySignsReady]

noncomputable def twoPassMaskReady (s : MachineState) (m : ℕ) : MachineState :=
  {s with pc := 703, indices := Function.update (Function.update s.indices 6 0) 0 m}

theorem twoPassSignsProgram_prepare_mask (s : MachineState) (m : ℕ)
    (hat : twoPassSignsProgram[s.pc]? = some (.indexLiteral 6 0 702))
    (hm : s.indices 18 = m) :
    execute twoPassSignsProgram 2 s = some (twoPassMaskReady s m) := by
  simp [execute, step, hat, twoPassSignsProgram_after_copy_signs, hm, twoPassMaskReady]

noncomputable def twoPassRightReady (s : MachineState) (m n : ℕ) : MachineState :=
  let indices := Function.update s.indices 6 3
  let indices := Function.update indices 0 (2 * m * n)
  let indices := Function.update indices 15 (twoPassRightBase m n)
  {s with pc := 766, indices := Function.update indices 16 (outerCoefficientBase m)}

theorem twoPassSignsProgram_prepare_right (s : MachineState) (m n : ℕ)
    (hat : twoPassSignsProgram[s.pc]? = some (.indexLiteral 6 0 757))
    (hm : s.indices 18 = m) (hn : s.indices 12 = n)
    (hRight : s.indices 17 = twoPassRightBase m n) :
    execute twoPassSignsProgram 10 s = some (twoPassRightReady s m n) := by
  have hp0 := twoPassSignsProgram_right_setup 0 (by omega)
  have hp1 := twoPassSignsProgram_right_setup 1 (by omega)
  have hp2 := twoPassSignsProgram_right_setup 2 (by omega)
  have hp3 := twoPassSignsProgram_right_setup 3 (by omega)
  have hp4 := twoPassSignsProgram_right_setup 4 (by omega)
  have hp5 := twoPassSignsProgram_right_setup 5 (by omega)
  have hp6 := twoPassSignsProgram_right_setup 6 (by omega)
  have hp7 := twoPassSignsProgram_right_setup 7 (by omega)
  have hp8 := twoPassSignsProgram_right_setup 8 (by omega)
  simp [execute, step, hat, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8,
    twoPassRightSetup, hm, hn, hRight, twoPassRightReady, outerCoefficientBase,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

noncomputable def twoPassSecondReady (s : MachineState) (m : ℕ) : MachineState :=
  {s with pc := 779, indices := Function.update (Function.update s.indices 6 0) 0 m}

theorem twoPassSignsProgram_prepare_second (s : MachineState) (m : ℕ)
    (hat : twoPassSignsProgram[s.pc]? = some (.indexLiteral 6 0 778))
    (hm : s.indices 18 = m) :
    execute twoPassSignsProgram 2 s = some (twoPassSecondReady s m) := by
  simp [execute, step, hat, twoPassSignsProgram_after_copy_right, hm, twoPassSecondReady]

theorem twoPassSigns_instruction_bound (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ n * (972 * m + 168) + 253 * m + 115) : t ≤ 1508 * n * m := by
  have hmn1 : n ≤ n * m := by nlinarith
  have hmn2 : m ≤ n * m := by nlinarith
  have hmn3 : 1 ≤ n * m := by nlinarith
  nlinarith

theorem twoPassSignsProgram_left (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hNonneg : ∀ i < m, 0 ≤ weights i)
    (hEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (coeffs j i))
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute twoPassSignsProgram t s = some final ∧
      twoPassSignsProgram[final.pc]? = some (.indexLiteral 6 0 757) ∧
      (∀ i < m, ∀ r < 8, final.memory (8 * i + r) =
        (maskCacheRow (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i)).registers r) ∧
      (∀ j < n, final.memory (twoPassLeftBase m n + j) = 1 ∨
        final.memory (twoPassLeftBase m n + j) = -1) ∧
      (∀ i < m, (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).z =
        ∑ j ∈ Finset.range n, (final.memory (twoPassLeftBase m n + j) : ℂ) * coeffs j i) ∧
      (∑ i ∈ Finset.range m, weights i) / 5 ≤
        (∑ i ∈ Finset.range m, if (∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n,
            (final.memory (twoPassLeftBase m n + j) : ℂ) * coeffs j i) then weights i else 0) ∧
      (∀ k, twoPassRightBase m n ≤ k → final.memory k = s.memory k) ∧
      final.indices 0 = m ∧ final.indices 12 = n ∧
      final.indices 17 = twoPassRightBase m n ∧ final.indices 18 = m ∧
      (∀ r, 19 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (480 * m + 87) + 151 * m + 62 := by
  let rows := fun i => outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i
  let ready := twoPassReady s m n
  have heSetup := twoPassSignsProgram_setup s m n hpc hm hn
  obtain ⟨ta, chosen, heA, hatA, hRowsA, hSignsA, hSignedA, hMassA, hOriginalA, hTailA,
      hmA, hnA, hMetaA, htA⟩ :=
    initialisedSigns_in_caller twoPassPrefix twoPassTailFirst (.indexLiteral 6 0 689)
      m n weights coeffs ready (by simp [ready, twoPassReady, twoPass_context_lengths.1])
      (by simpa [ready, twoPassReady] using hm) (by simpa [ready, twoPassReady] using hn)
      hWeights hNonneg hEnergy hTable
  rw [← twoPassSignsProgram_first] at heA hatA
  have h18A : chosen.indices 18 = m := by simpa [ready, twoPassReady] using hMetaA 18 (by omega)
  have h17A : chosen.indices 17 = twoPassRightBase m n := by
    simpa [ready, twoPassReady] using hMetaA 17 (by omega)
  have h15A : chosen.indices 15 = outerSignBase m n := by
    simpa [ready, twoPassReady] using hMetaA 15 (by omega)
  have h16A : chosen.indices 16 = twoPassLeftBase m n := by
    simpa [ready, twoPassReady] using hMetaA 16 (by omega)
  let copyReady := twoPassCopySignsReady chosen n
  have hePrepareCopy := twoPassSignsProgram_prepare_copy_signs chosen n hatA hnA
  obtain ⟨tc, copied, heC, hatC, hWordsC, hOutsideC, hmC, hMetaC, htC⟩ :=
    copyWords_in_caller twoPassBeforeCopySigns twoPassTailCopySigns (.indexLiteral 6 0 702)
      n (outerSignBase m n) (twoPassLeftBase m n) copyReady
      (by simp [copyReady, twoPassCopySignsReady, twoPass_context_lengths.2.1])
      (by simp [copyReady, twoPassCopySignsReady])
      (by simpa [copyReady, twoPassCopySignsReady] using h15A)
      (by simpa [copyReady, twoPassCopySignsReady] using h16A)
      (Or.inr (by simp [twoPassLeftBase]))
  rw [← twoPassSignsProgram_copy_signs] at heC hatC
  have h18C : copied.indices 18 = m := by
    simpa [copyReady, twoPassCopySignsReady] using (hMetaC 18 (by omega)).trans h18A
  let maskReady := twoPassMaskReady copied m
  have hePrepareMask := twoPassSignsProgram_prepare_mask copied m hatC h18C
  have hRowsC : ∀ i < m, ∀ r < 8, maskReady.memory (8 * i + r) = (rows i).registers r := by
    intro i hi r hr
    exact (hOutsideC _ (Or.inl (by dsimp [twoPassLeftBase, outerSignBase, outerCoefficientBase]; omega))).trans
      (hRowsA i hi r hr)
  obtain ⟨tm, final, heM, hatM, hRowsM, hOutsideM, hmM, hMetaM, htM⟩ :=
    maskPopulation_in_caller twoPassBeforeMask twoPassTailMask (.indexLiteral 6 0 757)
      m rows maskReady (by simp [maskReady, twoPassMaskReady, twoPass_context_lengths.2.2.1])
      (by simp [maskReady, twoPassMaskReady]) hRowsC
  rw [← twoPassSignsProgram_mask] at heM hatM
  have hLeft : ∀ j < n, final.memory (twoPassLeftBase m n + j) = chosen.memory (outerSignBase m n + j) := by
    intro j hj
    exact (hOutsideM _ (by dsimp [twoPassLeftBase, outerSignBase, outerCoefficientBase]; omega)).trans
      (hWordsC j hj)
  have hSigned : ∀ i < m, (rows i).z =
      ∑ j ∈ Finset.range n, (final.memory (twoPassLeftBase m n + j) : ℂ) * coeffs j i := by
    intro i hi
    rw [hSignedA i hi]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hLeft j (Finset.mem_range.mp hj)]
  refine ⟨12 + ta + 2 + tc + 2 + tm, final, ?_, hatM, hRowsM, ?_, hSigned, ?_, ?_,
    hmM, ?_, ?_, ?_, ?_, by nlinarith⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _
        (coordinateExecute_trans _ _ _ _ _ _
          (coordinateExecute_trans _ _ _ _ _ _
            (coordinateExecute_trans _ _ _ _ _ _ heSetup heA) hePrepareCopy) heC) hePrepareMask) heM
  · intro j hj
    rw [hLeft j hj]
    exact hSignsA j hj
  · convert hMassA using 1
    apply Finset.sum_congr rfl
    intro i hi
    have hForm : (∑ j ∈ Finset.range n,
        (final.memory (twoPassLeftBase m n + j) : ℂ) * coeffs j i) =
        ∑ j ∈ Finset.range n, (chosen.memory (outerSignBase m n + j) : ℂ) * coeffs j i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hLeft j (Finset.mem_range.mp hj)]
    rw [hForm]
  · intro k hk
    exact (hOutsideM k (by dsimp [twoPassRightBase, outerSignBase, outerCoefficientBase] at hk; omega)).trans
      ((hOutsideC k (Or.inr (by dsimp [twoPassRightBase, twoPassLeftBase] at hk ⊢; omega))).trans
        (hTailA k (by dsimp [twoPassRightBase] at hk; omega)))
  · simpa [maskReady, twoPassMaskReady, copyReady, twoPassCopySignsReady] using
      (hMetaM 12 (by omega)).trans ((hMetaC 12 (by omega)).trans hnA)
  · simpa [maskReady, twoPassMaskReady, copyReady, twoPassCopySignsReady] using
      (hMetaM 17 (by omega)).trans ((hMetaC 17 (by omega)).trans h17A)
  · simpa [maskReady, twoPassMaskReady] using (hMetaM 18 (by omega)).trans h18C
  · intro r hr
    have hr0 : r ≠ 0 := by omega
    have hr6 : r ≠ 6 := by omega
    have hr15 : r ≠ 15 := by omega
    have hr16 : r ≠ 16 := by omega
    have hr17 : r ≠ 17 := by omega
    have hr18 : r ≠ 18 := by omega
    calc
      final.indices r = maskReady.indices r := hMetaM r (by omega)
      _ = copied.indices r := by simp [maskReady, twoPassMaskReady, hr0, hr6]
      _ = copyReady.indices r := hMetaC r (by omega)
      _ = chosen.indices r := by simp [copyReady, twoPassCopySignsReady, hr0, hr6]
      _ = ready.indices r := hMetaA r (by omega)
      _ = s.indices r := by simp [ready, twoPassReady, hr6, hr15, hr16, hr17, hr18]

/-- Two actual initialized selections, with the first signs backed up before
the mask and the right coefficient table copied into the active table.
Only raw weights and the two stored coefficient tables are inputs. -/
theorem twoPassSignsProgram_correct (m n : ℕ) (weights : ℕ → ℝ)
    (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hNonneg : ∀ i < m, 0 ≤ weights i)
    (hLeftEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i))
    (hRightEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i))
    (hLeftTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (leftCoeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (leftCoeffs j i).im)
    (hRightTable : ∀ j < n, ∀ i < m,
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i) = (rightCoeffs j i).re ∧
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) = (rightCoeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute twoPassSignsProgram t s = some final ∧ Halted twoPassSignsProgram final ∧
      (∀ j < n, final.memory (twoPassLeftBase m n + j) = 1 ∨
        final.memory (twoPassLeftBase m n + j) = -1) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨
        final.memory (outerSignBase m n + j) = -1) ∧
      (∑ i ∈ Finset.range m, weights i) / 25 ≤
        (∑ i ∈ Finset.range m,
          if ((∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
              4 * Complex.normSq (∑ j ∈ Finset.range n,
                (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i)) ∧
            ((∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
              4 * Complex.normSq (∑ j ∈ Finset.range n,
                (final.memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i))
          then weights i else 0) ∧
      (∀ k, twoPassRightBase m n ≤ k → final.memory k = s.memory k) ∧
      final.indices 0 = m ∧ final.indices 12 = n ∧
      (∀ r, 19 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (972 * m + 168) + 253 * m + 115 := by
  let leftRows := fun i => outerRows m
    (fun k => canonicalMomentRow (weights k) leftCoeffs n k) leftCoeffs n i
  let maskedWeights := fun i => (maskCacheRow (leftRows i)).weight
  obtain ⟨tl, left, heL, hatL, hRowsL, hSignsL, hSignedL, hMassL, hTailL,
      hmL, hnL, h17L, h18L, hMetaL, htL⟩ :=
    twoPassSignsProgram_left m n weights leftCoeffs s hpc hm hn hWeights hNonneg hLeftEnergy hLeftTable
  let copyReady := twoPassRightReady left m n
  have hePrepare := twoPassSignsProgram_prepare_right left m n hatL h18L hnL h17L
  obtain ⟨tc, copied, heC, hatC, hWordsC, hOutsideC, hmC, hMetaC, htC⟩ :=
    copyWords_in_caller twoPassBeforeCopyRight twoPassTailCopyRight (.indexLiteral 6 0 778)
      (2 * m * n) (twoPassRightBase m n) (outerCoefficientBase m) copyReady
      (by simp [copyReady, twoPassRightReady, twoPass_context_lengths.2.2.2.1])
      (by simp [copyReady, twoPassRightReady]) (by simp [copyReady, twoPassRightReady])
      (by simp [copyReady, twoPassRightReady])
      (Or.inl (by dsimp [twoPassRightBase, outerSignBase]; omega))
  rw [← twoPassSignsProgram_copy_right] at heC hatC
  have h18C : copied.indices 18 = m := by
    simpa [copyReady, twoPassRightReady] using (hMetaC 18 (by omega)).trans h18L
  let secondReady := twoPassSecondReady copied m
  have hePrepareSecond := twoPassSignsProgram_prepare_second copied m hatC h18C
  have hSecondWeights : ∀ i < m, secondReady.memory (8 * i + 7) = maskedWeights i := by
    intro i hi
    have h := (hOutsideC _ (Or.inl (by dsimp [outerCoefficientBase]; omega))).trans (hRowsL i hi 7 (by omega))
    simpa [secondReady, twoPassSecondReady, maskedWeights, leftRows,
      SignScoreRow.registers, scalarSignScoreRegisters] using h
  have hSecondNonneg : ∀ i < m, 0 ≤ maskedWeights i := by
    intro i hi
    exact maskCacheRow_weight_nonneg (leftRows i)
      (by simpa [leftRows, outerRows_weight, canonicalMomentRow] using hNonneg i hi)
  have hSecondTable : ∀ j < n, ∀ i < m,
      secondReady.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (rightCoeffs j i).re ∧
      secondReady.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (rightCoeffs j i).im := by
    intro j hj i hi
    have hStep : 2 * m * (j + 1) ≤ 2 * m * n := Nat.mul_le_mul_left (2 * m) (by omega)
    have hReal : 2 * m * j + 2 * i < 2 * m * n := by nlinarith
    have hImag : 2 * m * j + 2 * i + 1 < 2 * m * n := by nlinarith
    constructor
    · calc
        _ = copyReady.memory (twoPassRightBase m n + 2 * m * j + 2 * i) := by
          simpa [secondReady, twoPassSecondReady, Nat.add_assoc] using hWordsC (2 * m * j + 2 * i) hReal
        _ = s.memory (twoPassRightBase m n + 2 * m * j + 2 * i) := hTailL _ (by omega)
        _ = _ := (hRightTable j hj i hi).1
    · calc
        _ = copyReady.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) := by
          simpa [secondReady, twoPassSecondReady, Nat.add_assoc] using hWordsC (2 * m * j + 2 * i + 1) hImag
        _ = s.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) := hTailL _ (by omega)
        _ = _ := (hRightTable j hj i hi).2
  have hnC : secondReady.indices 12 = n := by
    simpa [secondReady, twoPassSecondReady, copyReady, twoPassRightReady] using
      (hMetaC 12 (by omega)).trans hnL
  obtain ⟨tr, final, heR, hatR, hRowsR, hSignsR, hSignedR, hMassR, hOriginalR, hTailR,
      hmR, hnR, hMetaR, htR⟩ :=
    initialisedSigns_in_caller twoPassBeforeSecond [] .halt m n maskedWeights rightCoeffs secondReady
      (by simp [secondReady, twoPassSecondReady, twoPass_context_lengths.2.2.2.2.1])
      (by simp [secondReady, twoPassSecondReady]) hnC hSecondWeights hSecondNonneg hRightEnergy hSecondTable
  rw [← twoPassSignsProgram_second] at heR hatR
  have hLeftFinal : ∀ j < n, final.memory (twoPassLeftBase m n + j) = left.memory (twoPassLeftBase m n + j) := by
    intro j hj
    exact (hTailR _ (by dsimp [twoPassLeftBase]; omega)).trans
      (hOutsideC _ (Or.inr (by dsimp [twoPassLeftBase, outerSignBase]; omega)))
  have hLeftForm : ∀ i, (∑ j ∈ Finset.range n,
      (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) =
      ∑ j ∈ Finset.range n, (left.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i := by
    intro i
    apply Finset.sum_congr rfl
    intro j hj
    rw [hLeftFinal j (Finset.mem_range.mp hj)]
  have hLeftSigned : ∀ i < m, (leftRows i).z =
      ∑ j ∈ Finset.range n, (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i := by
    intro i hi
    rw [hLeftForm]
    exact hSignedL i hi
  have hMasked : ∀ i < m, maskedWeights i =
      if (∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
        4 * Complex.normSq (∑ j ∈ Finset.range n,
          (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) then weights i else 0 := by
    intro i hi
    change (maskCacheRow (outerRows m _ leftCoeffs n i)).weight = _
    rw [masked_canonical_chosen_weight, hLeftSigned i hi]
  have hLeftSum : (∑ i ∈ Finset.range m, maskedWeights i) =
      ∑ i ∈ Finset.range m, if (∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
        4 * Complex.normSq (∑ j ∈ Finset.range n,
          (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) then weights i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hMasked i (Finset.mem_range.mp hi)
  have hLeftMass : (∑ i ∈ Finset.range m, weights i) / 5 ≤ ∑ i ∈ Finset.range m, maskedWeights i := by
    rw [hLeftSum]
    simpa only [hLeftForm] using hMassL
  have hBoth : (∑ i ∈ Finset.range m,
      if (∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
        4 * Complex.normSq (∑ j ∈ Finset.range n,
          (final.memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i) then maskedWeights i else 0) =
      ∑ i ∈ Finset.range m,
        if ((∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
            4 * Complex.normSq (∑ j ∈ Finset.range n,
              (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i)) ∧
          ((∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
            4 * Complex.normSq (∑ j ∈ Finset.range n,
              (final.memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i)) then weights i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hMasked i (Finset.mem_range.mp hi)]
    by_cases hL : (∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
        4 * Complex.normSq (∑ j ∈ Finset.range n,
          (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) <;>
      by_cases hR : (∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
        4 * Complex.normSq (∑ j ∈ Finset.range n,
          (final.memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i) <;> simp [hL, hR]
  rw [hBoth] at hMassR
  refine ⟨tl + 10 + tc + 2 + tr, final, ?_, hatR, ?_, hSignsR, by linarith, ?_, hmR, hnR, ?_, by nlinarith⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _
        (coordinateExecute_trans _ _ _ _ _ _
          (coordinateExecute_trans _ _ _ _ _ _ heL hePrepare) heC) hePrepareSecond) heR
  · intro j hj
    rw [hLeftFinal j hj]
    exact hSignsL j hj
  · intro k hk
    exact (hTailR k (by dsimp [twoPassRightBase] at hk; omega)).trans
      ((hOutsideC k (Or.inr (by dsimp [twoPassRightBase, outerSignBase] at hk; omega))).trans
        (hTailL k hk))
  · intro r hr
    have hr0 : r ≠ 0 := by omega
    have hr6 : r ≠ 6 := by omega
    have hr15 : r ≠ 15 := by omega
    have hr16 : r ≠ 16 := by omega
    calc
      final.indices r = secondReady.indices r := hMetaR r (by omega)
      _ = copied.indices r := by simp [secondReady, twoPassSecondReady, hr0, hr6]
      _ = copyReady.indices r := hMetaC r (by omega)
      _ = left.indices r := by simp [copyReady, twoPassRightReady, hr0, hr6, hr15, hr16]
      _ = s.indices r := hMetaL r hr

theorem twoPassSigns_in_caller (before after : Program) (stop : Instruction)
    (m n : ℕ) (weights : ℕ → ℝ) (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hNonneg : ∀ i < m, 0 ≤ weights i)
    (hLeftEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i))
    (hRightEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i))
    (hLeftTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (leftCoeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (leftCoeffs j i).im)
    (hRightTable : ∀ j < n, ∀ i < m,
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i) = (rightCoeffs j i).re ∧
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) = (rightCoeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before twoPassSignsProgram after stop) t s = some final ∧
      (embedProgram before twoPassSignsProgram after stop)[final.pc]? = some stop ∧
      (∀ j < n, final.memory (twoPassLeftBase m n + j) = 1 ∨
        final.memory (twoPassLeftBase m n + j) = -1) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨
        final.memory (outerSignBase m n + j) = -1) ∧
      (∑ i ∈ Finset.range m, weights i) / 25 ≤
        (∑ i ∈ Finset.range m,
          if ((∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
              4 * Complex.normSq (∑ j ∈ Finset.range n,
                (final.memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i)) ∧
            ((∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
              4 * Complex.normSq (∑ j ∈ Finset.range n,
                (final.memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i))
          then weights i else 0) ∧
      (∀ k, twoPassRightBase m n ≤ k → final.memory k = s.memory k) ∧
      final.indices 0 = m ∧ final.indices 12 = n ∧
      (∀ r, 19 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (972 * m + 168) + 253 * m + 115 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hLeft, hRight, hMass, hTail, hDimension, hLimit, hMeta, ht⟩ :=
    twoPassSignsProgram_correct m n weights leftCoeffs rightCoeffs initial rfl hm hn
      hWeights hNonneg hLeftEnergy hRightEnergy hLeftTable hRightTable
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hLeft, hRight, hMass, hTail,
    hDimension, hLimit, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before twoPassSignsProgram after stop t initial final he
  · exact embedProgram_halt_target before twoPassSignsProgram after stop final hh

#print axioms twoPass_context_lengths
#print axioms twoPassSignsProgram_first
#print axioms twoPassSignsProgram_copy_signs
#print axioms twoPassSignsProgram_mask
#print axioms twoPassSignsProgram_copy_right
#print axioms twoPassSignsProgram_second
#print axioms twoPassSignsProgram_prefix
#print axioms twoPassSignsProgram_after_first
#print axioms twoPassSignsProgram_after_copy_signs
#print axioms twoPassSignsProgram_right_setup
#print axioms twoPassSignsProgram_after_copy_right
#print axioms twoPassSignsProgram_setup
#print axioms twoPassSignsProgram_prepare_copy_signs
#print axioms twoPassSignsProgram_prepare_mask
#print axioms twoPassSignsProgram_prepare_right
#print axioms twoPassSignsProgram_prepare_second
#print axioms twoPassSigns_instruction_bound
#print axioms twoPassSignsProgram_left
#print axioms twoPassSignsProgram_correct
#print axioms twoPassSigns_in_caller

end DeterministicSpectralRegularisation

/-! Actual eigenbranch derivatives and conditional marked univalent collision witnesses. -/

namespace DeterministicSpectralRegularisation

open Filter
open scoped Topology

theorem pencil_eigenbranch_local_identity {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) (φ : ℂ → ℂ)
    (t₀ : ℂ) (hBranch : ∀ᶠ t in 𝓝 t₀, (B + t • outerProduct u v).charpoly.IsRoot (φ t)) :
    ∀ᶠ t in 𝓝 t₀, B.charpoly.eval (φ t) = t * (rankOnePencilCoefficient B u v).eval (φ t) := by
  filter_upwards [hBranch] with t ht
  change (B + t • outerProduct u v).charpoly.eval (φ t) = 0 at ht
  rw [charpoly_rankOne_affine, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at ht
  exact sub_eq_zero.mp ht

/-- The actual differentiable eigenvalue branch has the source projector overlap
as its derivative. Existence of that branch remains an explicit premise. -/
theorem pencil_eigenbranch_derivative {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i : Fin n)
    (φ : ℂ → ℂ) (d : ℂ) (hφ : HasDerivAt φ d 0) (hφ0 : φ 0 = eigenvals i)
    (hBranch : ∀ᶠ t in 𝓝 (0 : ℂ), (B + t • outerProduct u v).charpoly.IsRoot (φ t)) :
    d = projectorOverlap (basisProjector X W i) u v := by
  have h := NLAPencilDerivative.root_branch_derivative B.charpoly (rankOnePencilCoefficient B u v)
    φ d (eigenvals i) hφ hφ0 (pencil_eigenbranch_local_identity B u v φ 0 hBranch)
    (charpoly_derivative_eval_eigenvalue_ne_zero B X W eigenvals hWX hB hSimple i)
  exact h.trans (rankOnePencilCoefficient_div_derivative B X W eigenvals hXW hWX hB hSimple u v i)

theorem pencil_eigenbranch_deriv {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i : Fin n)
    (φ : ℂ → ℂ) (hφ : DifferentiableAt ℂ φ 0) (hφ0 : φ 0 = eigenvals i)
    (hBranch : ∀ᶠ t in 𝓝 (0 : ℂ), (B + t • outerProduct u v).charpoly.IsRoot (φ t)) :
    deriv φ 0 = projectorOverlap (basisProjector X W i) u v := by
  exact pencil_eigenbranch_derivative B X W eigenvals hXW hWX hB hSimple u v i φ _ hφ.hasDerivAt hφ0 hBranch

/-- The source degree-one Koebe step, now with the actual spectral overlap.
A captured distinct old eigenvalue must be stationary in the whole pencil. -/
theorem marked_univalent_eigenbranch_hits_stationary {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i j : Fin n) (hji : j ≠ i)
    (φ : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hφ0 : φ 0 = eigenvals i)
    (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R)) (hinj : Set.InjOn φ (Metric.ball 0 R))
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R, (B + t • outerProduct u v).charpoly.IsRoot (φ t))
    (hMarked : 4 * ‖eigenvals j - eigenvals i‖ < R * ‖projectorOverlap (basisProjector X W i) u v‖) :
    ∃ t : ℂ, ‖t‖ < R ∧ φ t = eigenvals j ∧ projectorOverlap (basisProjector X W j) u v = 0 := by
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ Metric.ball (0 : ℂ) R :=
    Metric.isOpen_ball.mem_nhds (by simp [hR])
  have hDerivative := pencil_eigenbranch_deriv B X W eigenvals hXW hWX hB hSimple u v i φ
    (ha 0 (by simp [hR])).differentiableAt hφ0 (hNear.mono hBranch)
  obtain ⟨t, ht, hAt⟩ := univalent_branch_captures_neighbour φ R (eigenvals j) ha hinj
    (by rw [hφ0, hDerivative]; exact hMarked)
  have ht0 : t ≠ 0 := by
    intro he
    subst t
    exact hji (hSimple (hφ0.symm.trans hAt)).symm
  have hRoot := hBranch t (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  rw [hAt] at hRoot
  have hStationary := (rankOne_pencil_base_eigenvalue_root_iff B X W eigenvals hXW hWX hB hSimple u v j t).mp hRoot
  exact ⟨t, ht, hAt, hStationary.resolve_left ht0⟩

theorem pencil_root_derivative_identity_at (p q : Polynomial ℂ) (φ : ℂ → ℂ) (d t₀ : ℂ)
    (hφ : HasDerivAt φ d t₀)
    (hEq : ∀ᶠ t in 𝓝 t₀, p.eval (φ t) = t * q.eval (φ t)) :
    (p.derivative.eval (φ t₀) - t₀ * q.derivative.eval (φ t₀)) * d = q.eval (φ t₀) := by
  have hp := (p.hasDerivAt (φ t₀)).comp t₀ hφ
  have hq := (q.hasDerivAt (φ t₀)).comp t₀ hφ
  have hright := (hasDerivAt_id t₀).mul hq
  have hleft : HasDerivAt (fun t : ℂ => p.eval (φ t)) (p.derivative.eval (φ t₀) * d) t₀ := hp
  have hIdentity := (hleft.congr_of_eventuallyEq (hEq.mono (fun _ ht => ht.symm))).unique hright
  simp only [id_eq, one_mul, Function.comp_apply] at hIdentity
  linear_combination hIdentity

theorem pencil_charpoly_derivative_eval {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) (t z : ℂ) :
    (B + t • outerProduct u v).charpoly.derivative.eval z =
      B.charpoly.derivative.eval z - t * (rankOnePencilCoefficient B u v).derivative.eval z := by
  rw [charpoly_rankOne_affine]
  simp [Polynomial.derivative_sub, Polynomial.derivative_mul]

theorem polynomial_not_separable_of_double_root (p : Polynomial ℂ) (z : ℂ)
    (hRoot : p.eval z = 0) (hDerivative : p.derivative.eval z = 0) : ¬p.Separable := by
  intro h
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' p).mp h
  have he := congrArg (fun q : Polynomial ℂ => q.eval z) hab
  simp [hRoot, hDerivative] at he

/-- A captured stationary eigenvalue is an actual multiple characteristic root.
Nonzero branch derivative is reused from the attributed Ray injectivity theorem.
This proves a collision witness, not the global multiplicity-counting argument. -/
theorem marked_univalent_eigenbranch_has_collision {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i j : Fin n) (hji : j ≠ i)
    (φ : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hφ0 : φ 0 = eigenvals i)
    (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R)) (hinj : Set.InjOn φ (Metric.ball 0 R))
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R, (B + t • outerProduct u v).charpoly.IsRoot (φ t))
    (hMarked : 4 * ‖eigenvals j - eigenvals i‖ < R * ‖projectorOverlap (basisProjector X W i) u v‖) :
    ∃ t : ℂ, ‖t‖ < R ∧ φ t = eigenvals j ∧
      (B + t • outerProduct u v).charpoly.IsRoot (eigenvals j) ∧
      (B + t • outerProduct u v).charpoly.derivative.eval (eigenvals j) = 0 ∧
      ¬(B + t • outerProduct u v).charpoly.Separable := by
  obtain ⟨t, ht, hAt, hOverlap⟩ := marked_univalent_eigenbranch_hits_stationary B X W eigenvals
    hXW hWX hB hSimple u v i j hji φ R hR hφ0 ha hinj hBranch hMarked
  have htBall : t ∈ Metric.ball (0 : ℂ) R := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hRoot := hBranch t htBall
  rw [hAt] at hRoot
  have hQ : (rankOnePencilCoefficient B u v).eval (eigenvals j) = 0 :=
    (rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals hXW hWX hB hSimple u v j).mpr hOverlap
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball (0 : ℂ) R := Metric.isOpen_ball.mem_nhds htBall
  have hD := pencil_root_derivative_identity_at B.charpoly (rankOnePencilCoefficient B u v) φ (deriv φ t) t
    (ha t htBall).differentiableAt.hasDerivAt
    (pencil_eigenbranch_local_identity B u v φ t (hNear.mono hBranch))
  rw [hAt, hQ] at hD
  have hDNonzero : deriv φ t ≠ 0 := Set.InjOn.deriv_ne_zero hinj Metric.isOpen_ball htBall (ha t htBall)
  have hZero : B.charpoly.derivative.eval (eigenvals j) -
      t * (rankOnePencilCoefficient B u v).derivative.eval (eigenvals j) = 0 :=
    (mul_eq_zero.mp hD).resolve_right hDNonzero
  have hDerivative : (B + t • outerProduct u v).charpoly.derivative.eval (eigenvals j) = 0 := by
    rw [pencil_charpoly_derivative_eval]
    exact hZero
  exact ⟨t, ht, hAt, hRoot, hDerivative, polynomial_not_separable_of_double_root _ _ hRoot hDerivative⟩

end DeterministicSpectralRegularisation

/-! True parameter discriminant polynomial and exact separability-zero interpretation. -/

namespace DeterministicSpectralRegularisation

/-- Outer variable is the spectral variable; coefficient polynomials contain
the perturbation parameter. Fixed-size resultants give a true parameter polynomial. -/
noncomputable def parameterPolynomialPencil (p q : Polynomial ℂ) : Polynomial (Polynomial ℂ) :=
  p.map Polynomial.C - Polynomial.C Polynomial.X * q.map Polynomial.C

theorem parameterPolynomialPencil_map_eval (p q : Polynomial ℂ) (t : ℂ) :
    (parameterPolynomialPencil p q).map (Polynomial.evalRingHom t) = p - Polynomial.C t * q := by
  have hComp : (Polynomial.evalRingHom t).comp (Polynomial.C : ℂ →+* Polynomial ℂ) = RingHom.id ℂ := by
    ext z
    simp
  simp [parameterPolynomialPencil, Polynomial.map_map, hComp]

theorem discriminantSign_square (n : ℕ) :
    ((-1 : ℂ) ^ (n * (n - 1) / 2)) * ((-1 : ℂ) ^ (n * (n - 1) / 2)) = 1 := by
  rw [← pow_add, show n * (n - 1) / 2 + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) by omega, pow_mul]
  norm_num

noncomputable def pencilDiscriminantPolynomial {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) : Polynomial ℂ :=
  let P := parameterPolynomialPencil B.charpoly (rankOnePencilCoefficient B u v)
  Polynomial.C ((-1 : ℂ) ^ (n * (n - 1) / 2)) * Polynomial.resultant P P.derivative n (n - 1)

/-- The fixed-size resultant evaluates to the actual monic characteristic
discriminant at every parameter. Degree constancy comes from the matrix charpoly. -/
theorem pencilDiscriminantPolynomial_eval {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) :
    (pencilDiscriminantPolynomial B u v).eval t = (B + t • outerProduct u v).charpoly.discr := by
  let P := parameterPolynomialPencil B.charpoly (rankOnePencilCoefficient B u v)
  have hP : P.map (Polynomial.evalRingHom t) = (B + t • outerProduct u v).charpoly := by
    rw [parameterPolynomialPencil_map_eval, ← charpoly_rankOne_affine]
  have hResultant := Polynomial.resultant_map_map P P.derivative n (n - 1) (Polynomial.evalRingHom t)
  rw [← Polynomial.derivative_map, hP] at hResultant
  have hPositive : 0 < (B + t • outerProduct u v).charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast (show 0 < n by omega)
  have hRelation := Polynomial.resultant_deriv hPositive
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    (B + t • outerProduct u v).charpoly_monic.leadingCoeff, mul_one] at hRelation
  change (Polynomial.C ((-1 : ℂ) ^ (n * (n - 1) / 2)) * Polynomial.resultant P P.derivative n (n - 1)).eval t = _
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  change ((-1 : ℂ) ^ (n * (n - 1) / 2)) * (Polynomial.evalRingHom t) (Polynomial.resultant P P.derivative n (n - 1)) = _
  rw [← hResultant, hRelation, ← mul_assoc, discriminantSign_square, one_mul]

theorem pencilDiscriminantPolynomial_eval_zero {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n) (u v : Fin n → ℂ) :
    (pencilDiscriminantPolynomial B u v).eval 0 = B.charpoly.discr := by
  simpa using pencilDiscriminantPolynomial_eval hn B u v 0

theorem monic_discriminant_zero_iff_not_separable (p : Polynomial ℂ) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) : p.discr = 0 ↔ ¬p.Separable := by
  have hPositive : 0 < p.degree := (Polynomial.natDegree_pos_iff_degree_pos).mp hDegree
  have hRelation := Polynomial.resultant_deriv hPositive
  have hSign : (-1 : ℂ) ^ (p.natDegree * (p.natDegree - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hSame : Polynomial.resultant p p.derivative = 0 ↔ p.discr = 0 := by
    rw [Polynomial.natDegree_derivative, hRelation, hp.leadingCoeff, mul_one]
    simp [hSign]
  rw [← hSame, Polynomial.resultant_eq_zero_iff]
  simp [hp.ne_zero, Polynomial.separable_def]

theorem pencilDiscriminantPolynomial_zero_iff_not_separable {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) :
    (pencilDiscriminantPolynomial B u v).eval t = 0 ↔ ¬(B + t • outerProduct u v).charpoly.Separable := by
  rw [pencilDiscriminantPolynomial_eval hn]
  exact monic_discriminant_zero_iff_not_separable _ (B + t • outerProduct u v).charpoly_monic
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)

theorem pencilDiscriminantPolynomial_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (hSimple : B.charpoly.Separable) (u v : Fin n → ℂ) :
    (pencilDiscriminantPolynomial B u v).eval 0 ≠ 0 := by
  intro hZero
  have hNot := (pencilDiscriminantPolynomial_zero_iff_not_separable hn B u v 0).mp hZero
  exact hNot (by simpa using hSimple)

theorem pencilDiscriminantPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (hSimple : B.charpoly.Separable) (u v : Fin n → ℂ) :
    pencilDiscriminantPolynomial B u v ≠ 0 := by
  intro h
  exact pencilDiscriminantPolynomial_zero_ne_zero hn B hSimple u v (by simp [h])

end DeterministicSpectralRegularisation

/-! Actual scaled two-pass outputs, least dyadic directions and normalized joint mass. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- Shared witness records a genuinely computed least dyadic scale in the
observed branch. The exact branch uses k=0 only as a harmless uniform index. -/
def scalingWitness (dyadic : Bool) (n k : ℕ) : Prop :=
  if dyadic then n ≤ (2 ^ k) ^ 2 ∧ (∀ j < k, (2 ^ j) ^ 2 < n) ∧ k ≤ n ∧ 2 ^ k ≤ 2 * n
  else k = 0

def scalingDenominator (dyadic : Bool) (n k : ℕ) : ℕ := if dyadic then 2 * 2 ^ k else n

def outputNormalizerProgram (dyadic : Bool) : Program :=
  if dyadic then computedDyadicDirectionProgram else directionByCountProgram

def outputNormalizerLength (dyadic : Bool) : ℕ := if dyadic then 26 else 16

theorem outputNormalizerProgram_length (dyadic : Bool) :
    (outputNormalizerProgram dyadic).length = outputNormalizerLength dyadic := by
  cases dyadic <;> simp [outputNormalizerProgram, outputNormalizerLength,
    computedDyadicDirection_lengths.2.2, directionByCountProgram, directionScaleProgram_length]

theorem scalingWitness_unique (dyadic : Bool) (n k l : ℕ)
    (hk : scalingWitness dyadic n k) (hl : scalingWitness dyadic n l) : k = l := by
  cases dyadic
  · simpa [scalingWitness] using hk.trans hl.symm
  · simp only [scalingWitness, ↓reduceIte] at hk hl
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have h := hl.2.1 k hlt
      omega
    · have h := hk.2.1 l hgt
      omega

structure OutputNormalizedWords (n source destination D : ℕ) (initial final : MachineState) : Prop where
  words : ∀ j < n, final.memory (destination + j) = initial.memory (source + j) / (D : ℝ)
  outside : ∀ j, j < destination ∨ destination + n ≤ j → final.memory j = initial.memory j
  input : ∀ j < n, final.memory (source + j) = initial.memory (source + j)
  count : final.indices 0 = n
  limit : final.indices 12 = initial.indices 12
  indices : ∀ r, 19 ≤ r → final.indices r = initial.indices r

theorem outputNormalizer_in_caller (before after : Program) (stop : Instruction) (dyadic : Bool)
    (n source destination : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = n) (hn : 1 ≤ n)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : source + n ≤ destination ∨ destination + n ≤ source) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (embedProgram before (outputNormalizerProgram dyadic) after stop) t s = some final ∧
      (embedProgram before (outputNormalizerProgram dyadic) after stop)[final.pc]? = some stop ∧
      OutputNormalizedWords n source destination (scalingDenominator dyadic n k) s final ∧
      scalingWitness dyadic n k ∧ t ≤ (if dyadic then 28 * n else 7 * n + 9) := by
  cases dyadic
  · obtain ⟨t, final, he, hat, hWords, ht⟩ := directionScale_in_caller before after stop false n source destination s
      hpc hCount hSource hDestination (by simpa [directionScaleDenominator, hCount] using (show 0 < n by omega)) hSeparate.symm
    refine ⟨0, t, final, he, hat, ?_, rfl, ht⟩
    simp only [directionScaleDenominator, Bool.false_eq_true, ↓reduceIte, hCount] at hWords
    refine ⟨hWords.words, hWords.outside, hWords.input, hWords.count,
      hWords.indices 12 (by omega) (by omega), ?_⟩
    intro r hr
    exact hWords.indices r (by omega) (by omega)
  · obtain ⟨k, t, final, he, hat, hWords, hLarge, hMinimal, hk, hScale, ht⟩ :=
      computedDyadicDirection_in_caller before after stop n source destination s hpc hCount hn hSource hDestination hSeparate
    refine ⟨k, t, final, he, hat, ?_, ⟨hLarge, hMinimal, hk, hScale⟩,
      (computedDyadicDirection_linear_bound n k t hn hk ht).2⟩
    refine ⟨hWords.words, hWords.outside, hWords.input, hWords.count,
      hWords.indices 12 (by omega) (by omega) (by omega), ?_⟩
    intro r hr
    exact hWords.indices r (by omega) (by omega) (by omega)

/-- Fresh output lies beyond the immutable backup table. -/
def scaledOutputBase (m n : ℕ) : ℕ := twoPassRightBase m n + 2 * m * n

def scaledPairPrefix : Program := [
  .indexLiteral 6 0 1,
  .indexLiteral 1 10 2,
  .indexMul 19 0 1 3,
  .indexLiteral 1 3 4,
  .indexAdd 19 19 1 5,
  .indexLiteral 1 2 6,
  .indexMul 2 0 12 7,
  .indexMul 2 2 1 8,
  .indexAdd 20 19 2 9,
  .indexAdd 21 20 12 10,
  .indexAdd 22 21 12 11,
  .indexAdd 23 22 2 12,
  .indexAdd 0 12 6 13,
  .indexAdd 15 21 6 14,
  .indexAdd 16 23 6 15]

def scaledPairFirstCode (dyadic : Bool) : Program :=
  (outputNormalizerProgram dyadic).map (relocateInstruction 15
    (.indexLiteral 6 0 (15 + outputNormalizerLength dyadic)))

def scaledPairBetween (dyadic : Bool) : Program := [
  .indexAdd 15 20 6 (16 + outputNormalizerLength dyadic),
  .indexAdd 16 23 12 (17 + outputNormalizerLength dyadic)]

def scaledPairBeforeSecond (dyadic : Bool) : Program :=
  scaledPairPrefix ++ scaledPairFirstCode dyadic ++ scaledPairBetween dyadic

def scaledPairProgram (dyadic : Bool) : Program := scaledPairBeforeSecond dyadic ++
  (outputNormalizerProgram dyadic).map (relocateInstruction (17 + outputNormalizerLength dyadic) .halt)

theorem scaledPair_context_lengths (dyadic : Bool) :
    scaledPairPrefix.length = 15 ∧
    (scaledPairBeforeSecond dyadic).length = 17 + outputNormalizerLength dyadic ∧
    (scaledPairProgram dyadic).length = 17 + 2 * outputNormalizerLength dyadic := by
  simp [scaledPairPrefix, scaledPairBeforeSecond, scaledPairFirstCode, scaledPairBetween,
    scaledPairProgram, outputNormalizerProgram_length]
  omega

theorem scaledPairProgram_first (dyadic : Bool) :
    scaledPairProgram dyadic = embedProgram scaledPairPrefix (outputNormalizerProgram dyadic)
      (scaledPairBetween dyadic ++ (outputNormalizerProgram dyadic).map
        (relocateInstruction (17 + outputNormalizerLength dyadic) .halt))
      (.indexLiteral 6 0 (15 + outputNormalizerLength dyadic)) := by
  simp only [scaledPairProgram, scaledPairBeforeSecond, scaledPairFirstCode, embedProgram,
    (scaledPair_context_lengths dyadic).1, List.append_assoc]

theorem scaledPairProgram_second (dyadic : Bool) :
    scaledPairProgram dyadic = embedProgram (scaledPairBeforeSecond dyadic)
      (outputNormalizerProgram dyadic) [] .halt := by
  simp only [scaledPairProgram, embedProgram, (scaledPair_context_lengths dyadic).2.1, List.append_nil]

noncomputable def scaledPairReady (s : MachineState) (m n : ℕ) : MachineState :=
  {s with
    pc := 15
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update s.indices 6 0) 1 10) 19 (m * 10)) 1 3) 19 (m * 10 + 3)) 1 2)
          2 (m * n)) 2 (m * n * 2)) 20 (outerSignBase m n)) 21 (twoPassLeftBase m n))
          22 (twoPassRightBase m n)) 23 (scaledOutputBase m n)) 0 n) 15 (twoPassLeftBase m n))
          16 (scaledOutputBase m n)}

theorem scaledPairProgram_prefix (dyadic : Bool) (j : ℕ) (hj : j < 15) :
    (scaledPairProgram dyadic)[j]? = scaledPairPrefix[j]? := by
  rw [scaledPairProgram_first]
  simp only [embedProgram, List.append_assoc]
  exact List.getElem?_append_left (by simpa only [(scaledPair_context_lengths dyadic).1] using hj)

theorem scaledPairProgram_setup (dyadic : Bool) (s : MachineState) (m n : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute (scaledPairProgram dyadic) 15 s = some (scaledPairReady s m n) := by
  have hp0 := scaledPairProgram_prefix dyadic 0 (by omega)
  have hp1 := scaledPairProgram_prefix dyadic 1 (by omega)
  have hp2 := scaledPairProgram_prefix dyadic 2 (by omega)
  have hp3 := scaledPairProgram_prefix dyadic 3 (by omega)
  have hp4 := scaledPairProgram_prefix dyadic 4 (by omega)
  have hp5 := scaledPairProgram_prefix dyadic 5 (by omega)
  have hp6 := scaledPairProgram_prefix dyadic 6 (by omega)
  have hp7 := scaledPairProgram_prefix dyadic 7 (by omega)
  have hp8 := scaledPairProgram_prefix dyadic 8 (by omega)
  have hp9 := scaledPairProgram_prefix dyadic 9 (by omega)
  have hp10 := scaledPairProgram_prefix dyadic 10 (by omega)
  have hp11 := scaledPairProgram_prefix dyadic 11 (by omega)
  have hp12 := scaledPairProgram_prefix dyadic 12 (by omega)
  have hp13 := scaledPairProgram_prefix dyadic 13 (by omega)
  have hp14 := scaledPairProgram_prefix dyadic 14 (by omega)
  simp (config := { maxSteps := 500000 }) [execute, step, hp0, hp1, hp2, hp3, hp4,
    hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, scaledPairPrefix,
    scaledPairReady, hpc, hm, hn, scaledOutputBase, twoPassRightBase, twoPassLeftBase,
    outerSignBase, outerCoefficientBase, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
  simp only [Nat.mul_two, Nat.add_assoc]

structure ScaledPairWords (m n D : ℕ) (initial final : MachineState) : Prop where
  left : ∀ j < n, final.memory (scaledOutputBase m n + j) = initial.memory (twoPassLeftBase m n + j) / (D : ℝ)
  right : ∀ j < n, final.memory (scaledOutputBase m n + n + j) = initial.memory (outerSignBase m n + j) / (D : ℝ)
  outside : ∀ k, k < scaledOutputBase m n ∨ scaledOutputBase m n + 2 * n ≤ k → final.memory k = initial.memory k
  leftInput : ∀ j < n, final.memory (twoPassLeftBase m n + j) = initial.memory (twoPassLeftBase m n + j)
  rightInput : ∀ j < n, final.memory (outerSignBase m n + j) = initial.memory (outerSignBase m n + j)
  count : final.indices 0 = n
  limit : final.indices 12 = n
  indices : ∀ r, 24 ≤ r → final.indices r = initial.indices r


theorem scaledPairReady_indices (s : MachineState) (m n r : ℕ) (hr : 24 ≤ r) :
    (scaledPairReady s m n).indices r = s.indices r := by
  simp [scaledPairReady, show r ≠ 0 by omega, show r ≠ 1 by omega,
    show r ≠ 2 by omega, show r ≠ 6 by omega, show r ≠ 15 by omega,
    show r ≠ 16 by omega, show r ≠ 19 by omega, show r ≠ 20 by omega,
    show r ≠ 21 by omega, show r ≠ 22 by omega, show r ≠ 23 by omega]

noncomputable def scaledPairSecondReady (s : MachineState) (m n : ℕ) (dyadic : Bool) : MachineState :=
  {s with
    pc := 17 + outputNormalizerLength dyadic
    indices := Function.update (Function.update (Function.update s.indices 6 0)
      15 (outerSignBase m n)) 16 (scaledOutputBase m n + n)}

theorem scaledPairProgram_prepare_second (dyadic : Bool) (s : MachineState) (m n : ℕ)
    (hAt : (scaledPairProgram dyadic)[s.pc]? = some (.indexLiteral 6 0 (15 + outputNormalizerLength dyadic)))
    (hOriginal : s.indices 20 = outerSignBase m n) (hOutput : s.indices 23 = scaledOutputBase m n)
    (hLimit : s.indices 12 = n) :
    execute (scaledPairProgram dyadic) 3 s = some (scaledPairSecondReady s m n dyadic) := by
  have hOne : (scaledPairProgram dyadic)[15 + outputNormalizerLength dyadic]? =
      some (.indexAdd 15 20 6 (16 + outputNormalizerLength dyadic)) := by cases dyadic <;> rfl
  have hTwo : (scaledPairProgram dyadic)[16 + outputNormalizerLength dyadic]? =
      some (.indexAdd 16 23 12 (17 + outputNormalizerLength dyadic)) := by cases dyadic <;> rfl
  simp [execute, step, hAt, hOne, hTwo, hOriginal, hOutput, hLimit, scaledPairSecondReady]

theorem scaledPairProgram_correct (dyadic : Bool) (m n : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hLimit : s.indices 12 = n) (hn : 1 ≤ n) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledPairProgram dyadic) t s = some final ∧ Halted (scaledPairProgram dyadic) final ∧
      ScaledPairWords m n (scalingDenominator dyadic n k) s final ∧ scalingWitness dyadic n k ∧
      t ≤ (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  let ready := scaledPairReady s m n
  have heSetup := scaledPairProgram_setup dyadic s m n hpc hm hLimit
  have hReadyCount : ready.indices 0 = n := by simp [ready, scaledPairReady]
  have hReadyLimit : ready.indices 12 = n := by simpa [ready, scaledPairReady] using hLimit
  obtain ⟨k, tl, left, heLeft, hatLeft, hLeft, hk, htLeft⟩ :=
    outputNormalizer_in_caller scaledPairPrefix
      (scaledPairBetween dyadic ++ (outputNormalizerProgram dyadic).map
        (relocateInstruction (17 + outputNormalizerLength dyadic) .halt))
      (.indexLiteral 6 0 (15 + outputNormalizerLength dyadic)) dyadic n
      (twoPassLeftBase m n) (scaledOutputBase m n) ready
      (by simp [ready, scaledPairReady, (scaledPair_context_lengths dyadic).1]) hReadyCount hn
      (by simp [ready, scaledPairReady]) (by simp [ready, scaledPairReady])
      (Or.inl (by dsimp [scaledOutputBase, twoPassRightBase, twoPassLeftBase]; omega))
  rw [← scaledPairProgram_first] at heLeft hatLeft
  have hLeftLimit : left.indices 12 = n := hLeft.limit.trans hReadyLimit
  have hLeftOriginal : left.indices 20 = outerSignBase m n :=
    (hLeft.indices 20 (by omega)).trans (by simp [ready, scaledPairReady])
  have hLeftOutput : left.indices 23 = scaledOutputBase m n :=
    (hLeft.indices 23 (by omega)).trans (by simp [ready, scaledPairReady])
  let secondReady := scaledPairSecondReady left m n dyadic
  have hePrepare := scaledPairProgram_prepare_second dyadic left m n hatLeft hLeftOriginal hLeftOutput hLeftLimit
  obtain ⟨l, tr, final, heRight, hatRight, hRight, hl, htRight⟩ :=
    outputNormalizer_in_caller (scaledPairBeforeSecond dyadic) [] .halt dyadic n
      (outerSignBase m n) (scaledOutputBase m n + n) secondReady
      (by simp [secondReady, scaledPairSecondReady, (scaledPair_context_lengths dyadic).2.1])
      (by simpa [secondReady, scaledPairSecondReady] using hLeft.count) hn
      (by simp [secondReady, scaledPairSecondReady]) (by simp [secondReady, scaledPairSecondReady])
      (Or.inl (by dsimp [scaledOutputBase, twoPassRightBase]; omega))
  rw [← scaledPairProgram_second] at heRight hatRight
  have hSame : l = k := scalingWitness_unique dyadic n l k hl hk
  subst l
  have hOutside : ∀ j, j < scaledOutputBase m n ∨ scaledOutputBase m n + 2 * n ≤ j →
      final.memory j = s.memory j := by
    intro j hj
    calc
      final.memory j = secondReady.memory j := hRight.outside j (by omega)
      _ = left.memory j := rfl
      _ = ready.memory j := hLeft.outside j (by omega)
      _ = s.memory j := rfl
  have hWords : ScaledPairWords m n (scalingDenominator dyadic n k) s final := by
    refine ⟨?_, ?_, hOutside, ?_, ?_, hRight.count, ?_, ?_⟩
    · intro j hj
      calc
        final.memory (scaledOutputBase m n + j) = left.memory (scaledOutputBase m n + j) :=
          hRight.outside _ (Or.inl (by omega))
        _ = _ := hLeft.words j hj
    · intro j hj
      calc
        final.memory (scaledOutputBase m n + n + j) =
            left.memory (outerSignBase m n + j) / (scalingDenominator dyadic n k : ℝ) := hRight.words j hj
        _ = _ := by rw [hLeft.outside _ (Or.inl (by dsimp [scaledOutputBase, twoPassRightBase]; omega))]; rfl
    · intro j hj
      exact hOutside _ (Or.inl (by dsimp [scaledOutputBase, twoPassRightBase, twoPassLeftBase]; omega))
    · intro j hj
      exact hOutside _ (Or.inl (by dsimp [scaledOutputBase, twoPassRightBase]; omega))
    · exact hRight.limit.trans (by simpa [secondReady, scaledPairSecondReady] using hLeftLimit)
    · intro r hr
      calc
        final.indices r = secondReady.indices r := hRight.indices r (by omega)
        _ = left.indices r := by simp [secondReady, scaledPairSecondReady,
          show r ≠ 6 by omega, show r ≠ 15 by omega, show r ≠ 16 by omega]
        _ = ready.indices r := hLeft.indices r (by omega)
        _ = s.indices r := scaledPairReady_indices s m n r hr
  refine ⟨k, 15 + tl + 3 + tr, final, ?_, hatRight, hWords, hk, ?_⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _
        (coordinateExecute_trans _ _ _ _ _ _ heSetup heLeft) hePrepare) heRight
  · cases dyadic <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega


theorem scaledPair_in_caller (before after : Program) (stop : Instruction) (dyadic : Bool)
    (m n : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hm : s.indices 0 = m) (hLimit : s.indices 12 = n) (hn : 1 ≤ n) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (embedProgram before (scaledPairProgram dyadic) after stop) t s = some final ∧
      (embedProgram before (scaledPairProgram dyadic) after stop)[final.pc]? = some stop ∧
      ScaledPairWords m n (scalingDenominator dyadic n k) s final ∧ scalingWitness dyadic n k ∧
      t ≤ (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨k, t, final, he, hh, hWords, hk, ht⟩ := scaledPairProgram_correct dyadic m n initial rfl hm hLimit hn
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨k, t, relocateState before.length final, ?_, ?_, ?_, hk, ht⟩
  · simpa only [hStart] using embedProgram_execute before (scaledPairProgram dyadic) after stop t initial final he
  · exact embedProgram_halt_target before (scaledPairProgram dyadic) after stop final hh
  · rcases hWords with ⟨hl, hr, ho, hi, hj, hc, hn, hm⟩
    exact ⟨hl, hr, ho, hi, hj, hc, hn, hm⟩

/-- Retention refers to the two actual stored sign arrays. -/
def storedTwoPassMass (m n : ℕ) (weights : ℕ → ℝ)
    (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (memory : ℕ → ℝ) : Prop :=
  (∑ i ∈ Finset.range m, weights i) / 25 ≤
    ∑ i ∈ Finset.range m,
      if ((∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n,
            (memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i)) ∧
        ((∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n,
            (memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i))
      then weights i else 0

theorem storedTwoPassMass_congr (m n : ℕ) (weights : ℕ → ℝ)
    (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (a b : ℕ → ℝ)
    (hLeft : ∀ j < n, b (twoPassLeftBase m n + j) = a (twoPassLeftBase m n + j))
    (hRight : ∀ j < n, b (outerSignBase m n + j) = a (outerSignBase m n + j))
    (h : storedTwoPassMass m n weights leftCoeffs rightCoeffs a) :
    storedTwoPassMass m n weights leftCoeffs rightCoeffs b := by
  have hLF (i : ℕ) : (∑ j ∈ Finset.range n, (b (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) =
      ∑ j ∈ Finset.range n, (a (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hLeft j (Finset.mem_range.mp hj)]
  have hRF (i : ℕ) : (∑ j ∈ Finset.range n, (b (outerSignBase m n + j) : ℂ) * rightCoeffs j i) =
      ∑ j ∈ Finset.range n, (a (outerSignBase m n + j) : ℂ) * rightCoeffs j i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRight j (Finset.mem_range.mp hj)]
  simpa only [storedTwoPassMass, hLF, hRF] using h

structure StoredScaledPair (m n D : ℕ) (memory : ℕ → ℝ) : Prop where
  left : ∀ j < n, memory (scaledOutputBase m n + j) = memory (twoPassLeftBase m n + j) / (D : ℝ)
  right : ∀ j < n, memory (scaledOutputBase m n + n + j) = memory (outerSignBase m n + j) / (D : ℝ)

/-- Actual selector followed by actual normalization; all preparation is counted. -/
def scaledTwoPassPrefix : Program := twoPassSignsProgram.map (relocateInstruction 0 (coordinateJump 1456))

def scaledTwoPassProgram (dyadic : Bool) : Program := scaledTwoPassPrefix ++
  (scaledPairProgram dyadic).map (relocateInstruction 1456 .halt)

theorem scaledTwoPass_context_lengths (dyadic : Bool) :
    scaledTwoPassPrefix.length = 1456 ∧
      (scaledTwoPassProgram dyadic).length = 1473 + 2 * outputNormalizerLength dyadic := by
  simp [scaledTwoPassPrefix, scaledTwoPassProgram, twoPass_context_lengths.2.2.2.2.2,
    (scaledPair_context_lengths dyadic).2.2]
  omega

theorem scaledTwoPassProgram_select (dyadic : Bool) :
    scaledTwoPassProgram dyadic = embedProgram [] twoPassSignsProgram
      ((scaledPairProgram dyadic).map (relocateInstruction 1456 .halt)) (coordinateJump 1456) := by
  simp only [scaledTwoPassProgram, scaledTwoPassPrefix, embedProgram, List.length_nil, List.nil_append]

theorem scaledTwoPassProgram_scale (dyadic : Bool) :
    scaledTwoPassProgram dyadic = embedProgram scaledTwoPassPrefix (scaledPairProgram dyadic) [] .halt := by
  simp only [scaledTwoPassProgram, embedProgram, (scaledTwoPass_context_lengths dyadic).1, List.append_nil]

theorem scaledTwoPassProgram_correct (dyadic : Bool) (m n : ℕ) (weights : ℕ → ℝ)
    (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hLimit : s.indices 12 = n) (hn : 1 ≤ n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hNonneg : ∀ i < m, 0 ≤ weights i)
    (hLeftEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i))
    (hRightEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i))
    (hLeftTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (leftCoeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (leftCoeffs j i).im)
    (hRightTable : ∀ j < n, ∀ i < m,
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i) = (rightCoeffs j i).re ∧
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) = (rightCoeffs j i).im) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram dyadic) t s = some final ∧ Halted (scaledTwoPassProgram dyadic) final ∧
      StoredScaledPair m n (scalingDenominator dyadic n k) final.memory ∧ scalingWitness dyadic n k ∧
      (∀ j < n, final.memory (twoPassLeftBase m n + j) = 1 ∨ final.memory (twoPassLeftBase m n + j) = -1) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨ final.memory (outerSignBase m n + j) = -1) ∧
      storedTwoPassMass m n weights leftCoeffs rightCoeffs final.memory ∧
      (∀ j, twoPassRightBase m n ≤ j →
        j < scaledOutputBase m n ∨ scaledOutputBase m n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      final.indices 0 = n ∧ final.indices 12 = n ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (972 * m + 168) + 253 * m + 116 +
        (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  obtain ⟨ts, chosen, heSelect, hatSelect, hLeft, hRight, hMass, hTail, hmChosen, hnChosen, hMeta, htSelect⟩ :=
    twoPassSigns_in_caller [] ((scaledPairProgram dyadic).map (relocateInstruction 1456 .halt))
      (coordinateJump 1456) m n weights leftCoeffs rightCoeffs s hpc hm hLimit
      hWeights hNonneg hLeftEnergy hRightEnergy hLeftTable hRightTable
  rw [← scaledTwoPassProgram_select] at heSelect hatSelect
  let ready : MachineState := {chosen with pc := 1456}
  have heJump : execute (scaledTwoPassProgram dyadic) 1 chosen = some ready :=
    coordinateJump_execution _ chosen 1456 hatSelect
  obtain ⟨k, tp, final, hePair, hatPair, hWords, hk, htPair⟩ :=
    scaledPair_in_caller scaledTwoPassPrefix [] .halt dyadic m n ready
      (by simp [ready, (scaledTwoPass_context_lengths dyadic).1]) hmChosen hnChosen hn
  rw [← scaledTwoPassProgram_scale] at hePair hatPair
  have hStored : StoredScaledPair m n (scalingDenominator dyadic n k) final.memory := by
    constructor
    · intro j hj
      rw [hWords.left j hj, hWords.leftInput j hj]
    · intro j hj
      rw [hWords.right j hj, hWords.rightInput j hj]
  refine ⟨k, ts + 1 + tp, final, ?_, hatPair, hStored, hk, ?_, ?_, ?_, ?_, hWords.count, hWords.limit, ?_, by omega⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ heSelect heJump) hePair
  · intro j hj
    rw [hWords.leftInput j hj]
    exact hLeft j hj
  · intro j hj
    rw [hWords.rightInput j hj]
    exact hRight j hj
  · exact storedTwoPassMass_congr m n weights leftCoeffs rightCoeffs chosen.memory final.memory
      hWords.leftInput hWords.rightInput hMass
  · intro j hR hOutside
    exact (hWords.outside j hOutside).trans (hTail j hR)
  · intro r hr
    exact (hWords.indices r hr).trans (hMeta r (by omega))

theorem scaledTwoPass_instruction_bound (dyadic : Bool) (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ n * (972 * m + 168) + 253 * m + 116 +
      (if dyadic then 56 * n + 18 else 14 * n + 36)) : t ≤ 1700 * n * m := by
  have hmn1 : n ≤ n * m := by nlinarith
  have hmn2 : m ≤ n * m := by nlinarith
  have hmn3 : 1 ≤ n * m := by nlinarith
  cases dyadic <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> nlinarith


/-- One real output cell per complex coordinate, embedded with imaginary part zero. -/
noncomputable def storedOutputDirection (n : ℕ) (memory : ℕ → ℝ) (base : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => (memory (base + j) : ℂ))

def storedOutputSigns (n base D : ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ j < n, memory (base + j) = 1 / (D : ℝ) ∨ memory (base + j) = -(1 / (D : ℝ))

theorem storedScaledPair_signs (m n D : ℕ) (memory : ℕ → ℝ)
    (h : StoredScaledPair m n D memory)
    (hLeft : ∀ j < n, memory (twoPassLeftBase m n + j) = 1 ∨ memory (twoPassLeftBase m n + j) = -1)
    (hRight : ∀ j < n, memory (outerSignBase m n + j) = 1 ∨ memory (outerSignBase m n + j) = -1) :
    storedOutputSigns n (scaledOutputBase m n) D memory ∧
      storedOutputSigns n (scaledOutputBase m n + n) D memory := by
  constructor
  · intro j hj
    rw [h.left j hj]
    rcases hLeft j hj with hp | hm
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hm]; ring)
  · intro j hj
    rw [h.right j hj]
    rcases hRight j hj with hp | hm
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hm]; ring)

theorem storedOutputSigns_complex (n base D : ℕ) (memory : ℕ → ℝ)
    (h : storedOutputSigns n base D memory) (j : Fin n) :
    storedOutputDirection n memory base j = 1 / (D : ℂ) ∨
      storedOutputDirection n memory base j = -(1 / (D : ℂ)) := by
  exact directionReal_signs_complex _ D (h j j.isLt)

theorem storedOutputDirection_norm_square (n base D : ℕ) (memory : ℕ → ℝ)
    (h : storedOutputSigns n base D memory) :
    ‖storedOutputDirection n memory base‖ ^ 2 = (n : ℝ) / (D : ℝ) ^ 2 := by
  have hnorm : ∀ j : Fin n, ‖(memory (base + j) : ℂ)‖ = 1 / (D : ℝ) := by
    intro j
    have hNonneg : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
    rcases h j j.isLt with hValue | hValue <;>
      simp [hValue, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNonneg]
  simp only [storedOutputDirection, EuclideanSpace.norm_sq_eq, hnorm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem storedOutputDirection_exact_norm_le_one (n base : ℕ) (memory : ℕ → ℝ)
    (hn : 1 ≤ n) (h : storedOutputSigns n base n memory) :
    ‖storedOutputDirection n memory base‖ ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [storedOutputDirection_norm_square n base n memory h]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
  nlinarith

theorem storedOutputDirection_observed_norm_le_half (n base scale : ℕ) (memory : ℕ → ℝ)
    (hCover : n ≤ scale ^ 2) (hScale : 0 < scale)
    (h : storedOutputSigns n base (2 * scale) memory) :
    ‖storedOutputDirection n memory base‖ ≤ 1 / 2 := by
  have hCoverR : (n : ℝ) ≤ (scale : ℝ) ^ 2 := by exact_mod_cast hCover
  have hScaleR : (0 : ℝ) < scale := by exact_mod_cast hScale
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
  rw [storedOutputDirection_norm_square n base (2 * scale) memory h]
  push_cast
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (scale : ℝ)) ^ 2)).mpr
  nlinarith

theorem storedScaledPair_direction_bounds (dyadic : Bool) (m n k : ℕ) (memory : ℕ → ℝ)
    (hn : 1 ≤ n) (hk : scalingWitness dyadic n k)
    (h : StoredScaledPair m n (scalingDenominator dyadic n k) memory)
    (hLeft : ∀ j < n, memory (twoPassLeftBase m n + j) = 1 ∨ memory (twoPassLeftBase m n + j) = -1)
    (hRight : ∀ j < n, memory (outerSignBase m n + j) = 1 ∨ memory (outerSignBase m n + j) = -1) :
    (∀ j : Fin n,
      (storedOutputDirection n memory (scaledOutputBase m n) j = 1 / (scalingDenominator dyadic n k : ℂ) ∨
        storedOutputDirection n memory (scaledOutputBase m n) j = -(1 / (scalingDenominator dyadic n k : ℂ))) ∧
      (storedOutputDirection n memory (scaledOutputBase m n + n) j = 1 / (scalingDenominator dyadic n k : ℂ) ∨
        storedOutputDirection n memory (scaledOutputBase m n + n) j = -(1 / (scalingDenominator dyadic n k : ℂ)))) ∧
    ‖storedOutputDirection n memory (scaledOutputBase m n)‖ ≤ (if dyadic then 1 / 2 else 1) ∧
    ‖storedOutputDirection n memory (scaledOutputBase m n + n)‖ ≤ (if dyadic then 1 / 2 else 1) := by
  obtain ⟨hL, hR⟩ := storedScaledPair_signs m n _ memory h hLeft hRight
  refine ⟨fun j => ⟨storedOutputSigns_complex n _ _ memory hL j,
    storedOutputSigns_complex n _ _ memory hR j⟩, ?_, ?_⟩
  · cases dyadic
    · exact storedOutputDirection_exact_norm_le_one n _ memory hn hL
    · exact storedOutputDirection_observed_norm_le_half n _ (2 ^ k) memory hk.1 (by positivity) hL
  · cases dyadic
    · exact storedOutputDirection_exact_norm_le_one n _ memory hn hR
    · exact storedOutputDirection_observed_norm_le_half n _ (2 ^ k) memory hk.1 (by positivity) hR

theorem storedScaledPair_left_form (m n D : ℕ) (memory : ℕ → ℝ)
    (h : StoredScaledPair m n D memory) (coeffs : ℕ → ℂ) :
    (∑ j ∈ Finset.range n, (memory (scaledOutputBase m n + j) : ℂ) * coeffs j) =
      (∑ j ∈ Finset.range n, (memory (twoPassLeftBase m n + j) : ℂ) * coeffs j) / (D : ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h.left j (Finset.mem_range.mp hj)]
  push_cast
  ring

theorem storedScaledPair_right_form (m n D : ℕ) (memory : ℕ → ℝ)
    (h : StoredScaledPair m n D memory) (coeffs : ℕ → ℂ) :
    (∑ j ∈ Finset.range n, (memory (scaledOutputBase m n + n + j) : ℂ) * coeffs j) =
      (∑ j ∈ Finset.range n, (memory (outerSignBase m n + j) : ℂ) * coeffs j) / (D : ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h.right j (Finset.mem_range.mp hj)]
  push_cast
  ring


theorem scaledTwoPass_in_caller (before after : Program) (stop : Instruction) (dyadic : Bool) (m n : ℕ) (weights : ℕ → ℝ)
    (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hLimit : s.indices 12 = n) (hn : 1 ≤ n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hNonneg : ∀ i < m, 0 ≤ weights i)
    (hLeftEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i))
    (hRightEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i))
    (hLeftTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (leftCoeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (leftCoeffs j i).im)
    (hRightTable : ∀ j < n, ∀ i < m,
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i) = (rightCoeffs j i).re ∧
      s.memory (twoPassRightBase m n + 2 * m * j + 2 * i + 1) = (rightCoeffs j i).im) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (embedProgram before (scaledTwoPassProgram dyadic) after stop) t s = some final ∧ (embedProgram before (scaledTwoPassProgram dyadic) after stop)[final.pc]? = some stop ∧
      StoredScaledPair m n (scalingDenominator dyadic n k) final.memory ∧ scalingWitness dyadic n k ∧
      (∀ j < n, final.memory (twoPassLeftBase m n + j) = 1 ∨ final.memory (twoPassLeftBase m n + j) = -1) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨ final.memory (outerSignBase m n + j) = -1) ∧
      storedTwoPassMass m n weights leftCoeffs rightCoeffs final.memory ∧
      (∀ j, twoPassRightBase m n ≤ j →
        j < scaledOutputBase m n ∨ scaledOutputBase m n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      final.indices 0 = n ∧ final.indices 12 = n ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (972 * m + 168) + 253 * m + 116 +
        (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨k, t, final, he, hh, hStored, hk, hLeft, hRight, hMass, hOutside, hCount, hLimitFinal, hMeta, ht⟩ :=
    scaledTwoPassProgram_correct dyadic m n weights leftCoeffs rightCoeffs initial rfl hm hLimit hn
      hWeights hNonneg hLeftEnergy hRightEnergy hLeftTable hRightTable
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨k, t, relocateState before.length final, ?_, ?_, hStored, hk, hLeft, hRight,
    hMass, hOutside, hCount, hLimitFinal, hMeta, ht⟩
  · simpa only [hStart] using embedProgram_execute before (scaledTwoPassProgram dyadic) after stop t initial final he
  · exact embedProgram_halt_target before (scaledTwoPassProgram dyadic) after stop final hh
theorem storedScaledPair_scaled_mass (m n D : ℕ) (memory : ℕ → ℝ)
    (weights : ℕ → ℝ) (leftCoeffs rightCoeffs : ℕ → ℕ → ℂ) (hD : 0 < D)
    (h : StoredScaledPair m n D memory)
    (hMass : storedTwoPassMass m n weights leftCoeffs rightCoeffs memory) :
    (∑ i ∈ Finset.range m, weights i) / 25 ≤
      ∑ i ∈ Finset.range m,
        if ((∑ j ∈ Finset.range n, Complex.normSq (leftCoeffs j i)) ≤
            4 * ((D : ℝ) ^ 2 * Complex.normSq (∑ j ∈ Finset.range n,
              (memory (scaledOutputBase m n + j) : ℂ) * leftCoeffs j i))) ∧
          ((∑ j ∈ Finset.range n, Complex.normSq (rightCoeffs j i)) ≤
            4 * ((D : ℝ) ^ 2 * Complex.normSq (∑ j ∈ Finset.range n,
              (memory (scaledOutputBase m n + n + j) : ℂ) * rightCoeffs j i)))
        then weights i else 0 := by
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hLeftNorm (i : ℕ) :
      Complex.normSq (∑ j ∈ Finset.range n, (memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) =
        (D : ℝ) ^ 2 * Complex.normSq (∑ j ∈ Finset.range n,
          (memory (scaledOutputBase m n + j) : ℂ) * leftCoeffs j i) := by
    have hForm : (∑ j ∈ Finset.range n, (memory (twoPassLeftBase m n + j) : ℂ) * leftCoeffs j i) =
        (D : ℂ) * ∑ j ∈ Finset.range n, (memory (scaledOutputBase m n + j) : ℂ) * leftCoeffs j i := by
      rw [storedScaledPair_left_form m n D memory h]
      field_simp [hDC]
    rw [hForm]
    simp only [map_mul, Complex.normSq_natCast]
    ring
  have hRightNorm (i : ℕ) :
      Complex.normSq (∑ j ∈ Finset.range n, (memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i) =
        (D : ℝ) ^ 2 * Complex.normSq (∑ j ∈ Finset.range n,
          (memory (scaledOutputBase m n + n + j) : ℂ) * rightCoeffs j i) := by
    have hForm : (∑ j ∈ Finset.range n, (memory (outerSignBase m n + j) : ℂ) * rightCoeffs j i) =
        (D : ℂ) * ∑ j ∈ Finset.range n, (memory (scaledOutputBase m n + n + j) : ℂ) * rightCoeffs j i := by
      rw [storedScaledPair_right_form m n D memory h]
      field_simp [hDC]
    rw [hForm]
    simp only [map_mul, Complex.normSq_natCast]
    ring
  simpa only [storedTwoPassMass, hLeftNorm, hRightNorm] using hMass


theorem scaledPairProgram_lengths :
    (scaledPairProgram false).length = 49 ∧ (scaledPairProgram true).length = 69 := by
  constructor
  · simpa [outputNormalizerLength] using (scaledPair_context_lengths false).2.2
  · simpa [outputNormalizerLength] using (scaledPair_context_lengths true).2.2

theorem scaledTwoPassProgram_lengths :
    (scaledTwoPassProgram false).length = 1505 ∧ (scaledTwoPassProgram true).length = 1525 := by
  constructor
  · simpa [outputNormalizerLength] using (scaledTwoPass_context_lengths false).2
  · simpa [outputNormalizerLength] using (scaledTwoPass_context_lengths true).2

theorem scalingDenominator_positive (dyadic : Bool) (n k : ℕ) (hn : 1 ≤ n) :
    0 < scalingDenominator dyadic n k := by
  cases dyadic
  · simpa [scalingDenominator] using (show 0 < n by omega)
  · simp [scalingDenominator]

end DeterministicSpectralRegularisation

/-! Actual transitive permutation cycle-cost and finite monodromy ramification bounds. -/

noncomputable section

namespace NLAMonodromyCount

open Equiv Set
open scoped BigOperators

def factorEdgeSet {α : Type*} [DecidableEq α] (factors : List (α × α)) : Finset (Sym2 α) :=
  factors.toFinset.image (fun p => s(p.1, p.2))

def factorGraph {α : Type*} [DecidableEq α] (factors : List (α × α)) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet (factorEdgeSet factors : Set (Sym2 α))

def reachablePermSubgroup {α : Type*} (G : SimpleGraph α) : Subgroup (Perm α) where
  carrier := {σ | ∀ x, G.Reachable x (σ x)}
  one_mem' := by intro x; exact SimpleGraph.Reachable.refl x
  mul_mem' := by
    intro σ τ hσ hτ x
    exact (hτ x).trans (hσ (τ x))
  inv_mem' := by
    intro σ hσ x
    simpa using (hσ (σ⁻¹ x)).symm

theorem factor_endpoints_reachable {α : Type*} [DecidableEq α]
    (factors : List (α × α)) (a b : α) (hab : (a, b) ∈ factors) :
    (factorGraph factors).Reachable a b := by
  by_cases heq : a = b
  · subst b
    exact SimpleGraph.Reachable.refl a
  · apply SimpleGraph.Adj.reachable
    change s(a, b) ∈ (factorEdgeSet factors : Set (Sym2 α)) ∧ a ≠ b
    refine ⟨?_, heq⟩
    exact Finset.mem_image.mpr ⟨(a, b), List.mem_toFinset.mpr hab, rfl⟩

theorem factor_swap_mem_reachable_subgroup {α : Type*} [DecidableEq α]
    (factors : List (α × α)) (a b : α) (hab : (a, b) ∈ factors) :
    Equiv.swap a b ∈ reachablePermSubgroup (factorGraph factors) := by
  intro x
  have hreach := factor_endpoints_reachable factors a b hab
  by_cases hxa : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using hreach
  · by_cases hxb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using hreach.symm
    · simpa only [Equiv.swap_apply_of_ne_of_ne hxa hxb] using
        (SimpleGraph.Reachable.refl x : (factorGraph factors).Reachable x x)

def allFactors {ι α : Type*} [Fintype ι] (factors : ι → List (α × α)) : List (α × α) :=
  Finset.univ.toList.flatMap factors

theorem mem_allFactors {ι α : Type*} [Fintype ι] (factors : ι → List (α × α))
    (i : ι) (p : α × α) (hp : p ∈ factors i) : p ∈ allFactors factors := by
  apply List.mem_flatMap.mpr
  exact ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hp⟩

theorem allFactors_length {ι α : Type*} [Fintype ι] (factors : ι → List (α × α)) :
    (allFactors factors).length = ∑ i, (factors i).length := by
  simp [allFactors, List.length_flatMap]

/-- Group generation, rather than an assumed graph-connectivity premise,
forces all vertices into one component of the actual factor-edge graph. -/
theorem factorGraph_connected_of_generated_transitive {ι α : Type*}
    [Fintype ι] [DecidableEq α] [Nonempty α] (generators : ι → Perm α)
    (factors : ι → List (α × α))
    (hprod : ∀ i, ((factors i).map (fun p => Equiv.swap p.1 p.2)).prod = generators i)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    (factorGraph (allFactors factors)).Connected := by
  have hclosure : Subgroup.closure (Set.range generators) ≤
      reachablePermSubgroup (factorGraph (allFactors factors)) := by
    apply (Subgroup.closure_le (reachablePermSubgroup (factorGraph (allFactors factors)))).mpr
    rintro σ ⟨i, rfl⟩
    rw [← hprod i]
    apply Subgroup.list_prod_mem
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact factor_swap_mem_reachable_subgroup (allFactors factors) p.1 p.2
      (mem_allFactors factors i p hp)
  refine ⟨?_⟩
  intro x y
  obtain ⟨σ, hσ, hxy⟩ := htrans x y
  simpa only [hxy] using hclosure hσ x

theorem factorGraph_edge_count_le_length {α : Type*} [Fintype α] [DecidableEq α]
    (factors : List (α × α)) : Nat.card (factorGraph factors).edgeSet ≤ factors.length := by
  classical
  have hsubset : (factorGraph factors).edgeFinset ⊆ factorEdgeSet factors := by
    intro e he
    have he' : e ∈ (factorGraph factors).edgeSet := by simpa using he
    have hraw : e ∈ (factorEdgeSet factors : Set (Sym2 α)) \ Sym2.diagSet := by
      simpa only [factorGraph, SimpleGraph.edgeSet_fromEdgeSet] using he'
    exact hraw.1
  calc
    Nat.card (factorGraph factors).edgeSet = (factorGraph factors).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    _ ≤ (factorEdgeSet factors).card := Finset.card_mono hsubset
    _ ≤ factors.toFinset.card := Finset.card_image_le
    _ ≤ factors.length := List.toFinset_card_le factors

/-- A transitive generated permutation group on a nonempty finite fibre needs
at least card(fibre)-1 genuine transposition factors in total. Factor lists and
their product equalities are explicit; their edges are proved to connect. -/
theorem card_le_total_factors_add_one {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] (generators : ι → Perm α) (factors : ι → List (α × α))
    (hprod : ∀ i, ((factors i).map (fun p => Equiv.swap p.1 p.2)).prod = generators i)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    Fintype.card α ≤ (∑ i, (factors i).length) + 1 := by
  have hconnected := factorGraph_connected_of_generated_transitive generators factors hprod htrans
  have hc := hconnected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hc
  have hcount := factorGraph_edge_count_le_length (allFactors factors)
  rw [allFactors_length] at hcount
  exact hc.trans (Nat.add_le_add_right hcount 1)

/-- Consecutive points of a cycle list provide exactly length-1 candidate
transpositions. Loops, if supplied in a general list, are harmless identities. -/
def adjacentFactors {α : Type*} (points : List α) : List (α × α) := points.zip points.tail

theorem adjacentFactors_length {α : Type*} (points : List α) :
    (adjacentFactors points).length = points.length - 1 := by
  simp [adjacentFactors, List.length_zip]

theorem adjacentFactors_prod {α : Type*} [DecidableEq α] (points : List α) :
    ((adjacentFactors points).map (fun p => Equiv.swap p.1 p.2)).prod = points.formPerm := by
  induction points with
  | nil => rfl
  | cons a points ih =>
      cases points with
      | nil => rfl
      | cons b rest =>
          simpa only [adjacentFactors, List.tail_cons, List.zip_cons_cons, List.map_cons,
            List.prod_cons, List.formPerm_cons_cons] using congrArg (fun σ => Equiv.swap a b * σ) ih

/-- An actual cycle of support cardinality e is represented by exactly e-1
transpositions, using its own Mathlib cycle list rather than an assumed edge bound. -/
theorem isCycle_exists_factors {α : Type*} [Fintype α] [DecidableEq α]
    (c : Perm α) (hc : c.IsCycle) :
    ∃ factors : List (α × α),
      (factors.map (fun p => Equiv.swap p.1 p.2)).prod = c ∧ factors.length = c.support.card - 1 := by
  classical
  obtain ⟨x, hx⟩ := hc.nonempty_support
  have hcycle : c.cycleOf x = c := hc.cycleOf_eq (Equiv.Perm.mem_support.mp hx)
  refine ⟨adjacentFactors (c.toList x), ?_, ?_⟩
  · rw [adjacentFactors_prod, Equiv.Perm.formPerm_toList, hcycle]
  · rw [adjacentFactors_length, Equiv.Perm.length_toList, hcycle]

theorem cycle_list_exists_factors {α : Type*} [Fintype α] [DecidableEq α]
    (cycles : List (Perm α)) (hcycles : ∀ c ∈ cycles, c.IsCycle) :
    ∃ factors : List (α × α),
      (factors.map (fun p => Equiv.swap p.1 p.2)).prod = cycles.prod ∧
        factors.length = (cycles.map (fun c => c.support.card - 1)).sum := by
  induction cycles with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cycles ih =>
      obtain ⟨first, hfirst, hfirstLength⟩ := isCycle_exists_factors c (hcycles c (by simp))
      obtain ⟨rest, hrest, hrestLength⟩ := ih (fun d hd => hcycles d (List.mem_cons_of_mem _ hd))
      refine ⟨first ++ rest, ?_, ?_⟩
      · simp only [List.map_append, List.prod_append, hfirst, hrest, List.prod_cons]
      · simp only [List.length_append, hfirstLength, hrestLength, List.map_cons, List.sum_cons]

/-- Sum of e-1 for the actual nontrivial disjoint cycles. Fixed points have
cost zero and are omitted by Mathlib's cycleFactorsFinset. -/
def ramificationCost {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℕ :=
  ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)

theorem exists_factors_length_ramificationCost {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) :
    ∃ factors : List (α × α),
      (factors.map (fun p => Equiv.swap p.1 p.2)).prod = σ ∧ factors.length = ramificationCost σ := by
  classical
  obtain ⟨cycles, hprod, hcycles, hdisjoint⟩ := σ.truncCycleFactors.out
  obtain ⟨factors, hfactorProd, hfactorLength⟩ := cycle_list_exists_factors cycles hcycles
  have hnodup := Equiv.Perm.nodup_of_pairwise_disjoint_cycles hcycles hdisjoint
  have hfin : σ.cycleFactorsFinset = cycles.toFinset :=
    (Equiv.Perm.cycleFactorsFinset_eq_list_toFinset hnodup).mpr ⟨hcycles, hdisjoint, hprod⟩
  refine ⟨factors, hfactorProd.trans hprod, ?_⟩
  rw [hfactorLength, ramificationCost, hfin, List.sum_toFinset _ hnodup]

/-- Finite transitive monodromy needs total ramification at least j-1.
The cost is computed from the actual cycle factors of each actual generator. -/
theorem card_le_ramificationCost_add_one {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] (generators : ι → Perm α)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    Fintype.card α ≤ (∑ i, ramificationCost (generators i)) + 1 := by
  classical
  choose factors hprod hlength using fun i => exists_factors_length_ramificationCost (generators i)
  have hc := card_le_total_factors_add_one generators factors hprod htrans
  simpa only [hlength] using hc

theorem card_sub_one_le_ramificationCost {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] (generators : ι → Perm α)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    Fintype.card α - 1 ≤ ∑ i, ramificationCost (generators i) := by
  exact Nat.sub_le_iff_le_add.mpr (card_le_ramificationCost_add_one generators htrans)

/-- The j>=2 consequence used to pay at least half the marked sheets in the
source collision proof. This is an exact natural-number inequality. -/
theorem card_le_twice_ramificationCost {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] (generators : ι → Perm α) (hj : 2 ≤ Fintype.card α)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    Fintype.card α ≤ 2 * ∑ i, ramificationCost (generators i) := by
  have hc := card_le_ramificationCost_add_one generators htrans
  have hcost : 1 ≤ ∑ i, ramificationCost (generators i) := Nat.succ_le_succ_iff.mp (hj.trans hc)
  exact hc.trans ((Nat.add_le_add_left hcost _).trans_eq (two_mul _).symm)

/-- Standard Mathlib pretransitivity of the actual generated subgroup implies
the same bound; no transposition-generated whole-symmetric-group assumption
is imposed on the original monodromy generators. -/
theorem card_sub_one_le_ramificationCost_of_pretransitive {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α] (generators : ι → Perm α)
    [MulAction.IsPretransitive (Subgroup.closure (Set.range generators)) α] :
    Fintype.card α - 1 ≤ ∑ i, ramificationCost (generators i) := by
  apply card_sub_one_le_ramificationCost generators
  intro x y
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Subgroup.closure (Set.range generators)) x y
  exact ⟨σ.val, σ.property, hσ⟩

theorem half_card_le_real_ramificationCost {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] (generators : ι → Perm α) (hj : 2 ≤ Fintype.card α)
    (htrans : ∀ x y : α, ∃ σ ∈ Subgroup.closure (Set.range generators), σ x = y) :
    (Fintype.card α : ℝ) / 2 ≤ ∑ i, (ramificationCost (generators i) : ℝ) := by
  have hc : (Fintype.card α : ℝ) ≤ 2 * ∑ i, (ramificationCost (generators i) : ℝ) := by
    exact_mod_cast card_le_twice_ramificationCost generators hj htrans
  apply (div_le_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).mpr
  simpa only [mul_comm] using hc

end NLAMonodromyCount

end

/-! Actual pole-free rational map properness and compact closed lemniscates. -/

noncomputable section

namespace NLAProperRationalMap

open Filter Set Bornology Asymptotics
open scoped Topology

def closedLemniscate (p q : Polynomial ℂ) (R : ℝ) : Set ℂ :=
  {z | ‖p.eval z‖ ≤ R * ‖q.eval z‖}

abbrev PoleFreeDomain (q : Polynomial ℂ) := {z : ℂ // q.eval z ≠ 0}

def rationalMap (p q : Polynomial ℂ) (z : PoleFreeDomain q) : ℂ :=
  p.eval z.val / q.eval z.val

theorem reciprocal_ratio_tendsto_zero (p q : Polynomial ℂ) (hdeg : q.degree < p.degree) :
    Tendsto (fun z => q.eval z / p.eval z) (cobounded ℂ) (𝓝 0) :=
  (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero

theorem closedLemniscate_closed (p q : Polynomial ℂ) (R : ℝ) :
    IsClosed (closedLemniscate p q R) :=
  isClosed_le p.continuous.norm (continuous_const.mul q.continuous.norm)

theorem closedLemniscate_zero (p q : Polynomial ℂ) :
    closedLemniscate p q 0 = {z | p.eval z = 0} := by
  ext z
  simp [closedLemniscate]

theorem closedLemniscate_bounded (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (R : ℝ) (hR : 0 ≤ R) :
    IsBounded (closedLemniscate p q R) := by
  have hqdeg : (0 : WithBot ℕ) ≤ q.degree := by
    rw [Polynomial.degree_eq_natDegree hq]
    exact_mod_cast Nat.zero_le q.natDegree
  have hpdeg : (0 : WithBot ℕ) < p.degree := hqdeg.trans_lt hdeg
  have hpos : ∀ᶠ z in cobounded ℂ, 0 < ‖p.eval z‖ :=
    (p.tendsto_norm_atTop hpdeg tendsto_norm_cobounded_atTop).eventually_gt_atTop 0
  have hsmall : (fun z => (R : ℂ) * q.eval z) =o[cobounded ℂ] p.eval :=
    (Polynomial.isLittleO_cobounded_of_degree_lt hdeg).const_mul_left (R : ℂ)
  have hlt := hsmall.eventuallyLT_norm_of_eventually_pos hpos
  change {z | ¬‖p.eval z‖ ≤ R * ‖q.eval z‖} ∈ cobounded ℂ
  filter_upwards [hlt] with z hz
  apply not_le_of_gt
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR] using hz

theorem closedLemniscate_compact (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (closedLemniscate p q R) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨closedLemniscate_closed p q R, closedLemniscate_bounded p q hq hdeg R hR⟩

theorem coprime_no_common_eval_zero (p q : Polynomial ℂ) (hcop : IsCoprime p q)
    (z : ℂ) : p.eval z ≠ 0 ∨ q.eval z ≠ 0 := by
  by_contra! h
  rcases hcop with ⟨a, b, hab⟩
  have heq := congrArg (fun r : Polynomial ℂ => r.eval z) hab
  simp [h.1, h.2] at heq

theorem closedLemniscate_no_poles (p q : Polynomial ℂ) (hcop : IsCoprime p q)
    (R : ℝ) (z : ℂ) (hz : z ∈ closedLemniscate p q R) : q.eval z ≠ 0 := by
  intro hqz
  have hpz : p.eval z = 0 := by
    have hnorm : ‖p.eval z‖ ≤ 0 := by simpa [closedLemniscate, hqz] using hz
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  exact (coprime_no_common_eval_zero p q hcop z).elim (fun h => h hpz) (fun h => h hqz)

theorem closedLemniscate_empty_of_neg (p q : Polynomial ℂ) (hcop : IsCoprime p q)
    (R : ℝ) (hR : R < 0) : closedLemniscate p q R = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hqz := closedLemniscate_no_poles p q hcop R z hz
  have hpos : 0 < ‖q.eval z‖ := norm_pos_iff.mpr hqz
  have hlt : R * ‖q.eval z‖ < 0 := mul_neg_of_neg_of_pos hR hpos
  exact (not_lt_of_ge (norm_nonneg (p.eval z))) ((show ‖p.eval z‖ ≤ R * ‖q.eval z‖ from hz).trans_lt hlt)

theorem poleFreeDomain_open (q : Polynomial ℂ) : IsOpen {z : ℂ | q.eval z ≠ 0} :=
  isOpen_ne_fun q.continuous continuous_const

theorem rationalMap_continuous (p q : Polynomial ℂ) : Continuous (rationalMap p q) :=
  (p.continuous.comp continuous_subtype_val).div
    (q.continuous.comp continuous_subtype_val) (fun z => z.property)

theorem rationalMap_analyticOnNhd (p q : Polynomial ℂ) :
    AnalyticOnNhd ℂ (fun z => p.eval z / q.eval z) {z | q.eval z ≠ 0} := by
  exact ((AnalyticOnNhd.eval_polynomial p).mono (subset_univ _)).div
    ((AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)) (fun _ hz => hz)

theorem rationalMap_mem_closedBall_iff (p q : Polynomial ℂ) (z : PoleFreeDomain q) (R : ℝ) :
    rationalMap p q z ∈ Metric.closedBall 0 R ↔ z.val ∈ closedLemniscate p q R := by
  simp only [Metric.mem_closedBall, dist_zero_right, rationalMap, norm_div, closedLemniscate,
    mem_ofPred_eq]
  exact div_le_iff₀ (norm_pos_iff.mpr z.property)

theorem rationalMap_closedBall_image (p q : Polynomial ℂ) (hcop : IsCoprime p q) (R : ℝ) :
    Subtype.val '' (rationalMap p q ⁻¹' Metric.closedBall 0 R) = closedLemniscate p q R := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (rationalMap_mem_closedBall_iff p q w R).mp hw
  · intro hz
    let w : PoleFreeDomain q := ⟨z, closedLemniscate_no_poles p q hcop R z hz⟩
    exact ⟨w, (rationalMap_mem_closedBall_iff p q w R).mpr hz, rfl⟩

theorem rationalMap_compact_preimage (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (K : Set ℂ) (hK : IsCompact K) : IsCompact (rationalMap p q ⁻¹' K) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R := max 0 r
  let S := closedLemniscate p q R
  have hS : IsCompact S := closedLemniscate_compact p q hq hdeg R (le_max_left _ _)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let embed : S → PoleFreeDomain q := fun z =>
    ⟨z.val, closedLemniscate_no_poles p q hcop R z.val z.property⟩
  have hembed : Continuous embed := continuous_subtype_val.subtype_mk _
  have hclosed : IsClosed ((rationalMap p q ∘ embed) ⁻¹' K) :=
    hK.isClosed.preimage ((rationalMap_continuous p q).comp hembed)
  have himage := hclosed.isCompact.image hembed
  have heq : embed '' ((rationalMap p q ∘ embed) ⁻¹' K) = rationalMap p q ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hnorm : ‖rationalMap p q z‖ ≤ R := (hr _ hz).trans (le_max_right _ _)
      have hzS : z.val ∈ S := (rationalMap_mem_closedBall_iff p q z R).mp
        (by simpa using hnorm)
      let w : S := ⟨z.val, hzS⟩
      have hembedw : embed w = z := Subtype.ext rfl
      refine ⟨w, ?_, hembedw⟩
      change rationalMap p q (embed w) ∈ K
      rw [hembedw]
      exact hz
  rwa [heq] at himage

theorem rationalMap_isProperMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsProperMap (rationalMap p q) := by
  exact isProperMap_iff_isCompact_preimage.mpr
    ⟨rationalMap_continuous p q, fun {K} hK => rationalMap_compact_preimage p q hq hdeg hcop K hK⟩

#print axioms reciprocal_ratio_tendsto_zero
#print axioms closedLemniscate_closed
#print axioms closedLemniscate_zero
#print axioms closedLemniscate_bounded
#print axioms closedLemniscate_compact
#print axioms coprime_no_common_eval_zero
#print axioms closedLemniscate_no_poles
#print axioms closedLemniscate_empty_of_neg
#print axioms poleFreeDomain_open
#print axioms rationalMap_continuous
#print axioms rationalMap_analyticOnNhd
#print axioms rationalMap_mem_closedBall_iff
#print axioms rationalMap_closedBall_image
#print axioms rationalMap_compact_preimage
#print axioms rationalMap_isProperMap

end NLAProperRationalMap

end

/-! Actual quotient local ramification and critical-polynomial root multiplicities. -/

noncomputable section

namespace NLALocalRamification

open Polynomial Filter
open scoped Topology

def criticalPolynomial (f q : Polynomial ℂ) : Polynomial ℂ := f.derivative * q - f * q.derivative

theorem criticalPolynomial_sub_multiple (f q : Polynomial ℂ) (t0 : ℂ) :
    criticalPolynomial (f - Polynomial.C t0 * q) q = criticalPolynomial f q := by
  simp only [criticalPolynomial, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  ring

def criticalBracket (q H : Polynomial ℂ) (w : ℂ) (e : ℕ) : Polynomial ℂ :=
  Polynomial.C (e : ℂ) * H * q + (Polynomial.X - Polynomial.C w) * (H.derivative * q - H * q.derivative)

theorem criticalPolynomial_of_root_factor (q H : Polynomial ℂ) (w : ℂ) (k : ℕ) :
    criticalPolynomial ((Polynomial.X - Polynomial.C w) ^ (k + 1) * H) q =
      (Polynomial.X - Polynomial.C w) ^ k * criticalBracket q H w (k + 1) := by
  unfold criticalPolynomial criticalBracket
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow_succ, Polynomial.derivative_X_sub_C]
  simp only [mul_one, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem criticalBracket_eval (q H : Polynomial ℂ) (w : ℂ) (e : ℕ) :
    (criticalBracket q H w e).eval w = (e : ℂ) * H.eval w * q.eval w := by
  simp only [criticalBracket, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]

theorem root_factor_nonvanishing (p : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ) :
    ∃ H : Polynomial ℂ, p = (Polynomial.X - Polynomial.C w) ^ p.rootMultiplicity w * H ∧ H.eval w ≠ 0 := by
  obtain ⟨H, hfactor, hnotdvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp w
  refine ⟨H, hfactor, ?_⟩
  intro hz
  exact hnotdvd (Polynomial.dvd_iff_isRoot.mpr hz)

/-- At a zero of positive finite multiplicity e, the critical polynomial is
nonzero and has exactly multiplicity e-1 if the denominator is nonvanishing. -/
theorem criticalPolynomial_rootMultiplicity (p q : Polynomial ℂ) (w : ℂ)
    (hp : p ≠ 0) (hroot : p.eval w = 0) (hq : q.eval w ≠ 0) :
    criticalPolynomial p q ≠ 0 ∧
      (criticalPolynomial p q).rootMultiplicity w = p.rootMultiplicity w - 1 := by
  classical
  have he : 0 < p.rootMultiplicity w := (Polynomial.rootMultiplicity_pos hp).mpr hroot
  obtain ⟨H, hfactor, hH⟩ := root_factor_nonvanishing p hp w
  let k := p.rootMultiplicity w - 1
  have heq : p.rootMultiplicity w = k + 1 := (Nat.sub_add_cancel (Nat.succ_le_iff.mpr he)).symm
  rw [heq] at hfactor
  have hcrit : criticalPolynomial p q =
      (Polynomial.X - Polynomial.C w) ^ k * criticalBracket q H w (k + 1) := by
    rw [hfactor, criticalPolynomial_of_root_factor]
  have hcast : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hbracketEval : (criticalBracket q H w (k + 1)).eval w ≠ 0 := by
    rw [criticalBracket_eval]
    exact mul_ne_zero (mul_ne_zero hcast hH) hq
  have hbracket : criticalBracket q H w (k + 1) ≠ 0 := by
    intro hz
    simp only [hz, Polynomial.eval_zero, ne_eq, not_true_eq_false] at hbracketEval
  have hproduct : (Polynomial.X - Polynomial.C w) ^ k * criticalBracket q H w (k + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero w)) hbracket
  refine ⟨hcrit.symm ▸ hproduct, ?_⟩
  rw [hcrit, Polynomial.rootMultiplicity_mul hproduct, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hbracketEval, add_zero]

/-- Exact source pencil form. Nonzeroness of f'*q-f*q' is derived, never an input. -/
theorem pencil_critical_rootMultiplicity (f q : Polynomial ℂ) (t0 w : ℂ)
    (hP : f - Polynomial.C t0 * q ≠ 0)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    1 ≤ (f - Polynomial.C t0 * q).rootMultiplicity w ∧ criticalPolynomial f q ≠ 0 ∧
      (criticalPolynomial f q).rootMultiplicity w =
        (f - Polynomial.C t0 * q).rootMultiplicity w - 1 := by
  have he := (Polynomial.rootMultiplicity_pos hP).mpr hroot
  have hc := criticalPolynomial_rootMultiplicity (f - Polynomial.C t0 * q) q w hP hroot hq
  rw [criticalPolynomial_sub_multiple] at hc
  exact ⟨Nat.succ_le_iff.mpr he, hc⟩

def polynomialQuotient (f q : Polynomial ℂ) (z : ℂ) : ℂ := f.eval z / q.eval z

theorem polynomial_eval_analyticAt (p : Polynomial ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun z => p.eval z) w :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) w (by trivial)

theorem polynomialQuotient_analyticAt (p q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    AnalyticAt ℂ (polynomialQuotient p q) w :=
  (polynomial_eval_analyticAt p w).div (polynomial_eval_analyticAt q w) hq

/-- Polynomial root multiplicity is exactly analytic zero order after division
by a denominator nonvanishing at the point. The numerator is explicitly nonzero. -/
theorem analyticOrderAt_polynomialQuotient (p q : Polynomial ℂ) (w : ℂ)
    (hp : p ≠ 0) (hq : q.eval w ≠ 0) :
    analyticOrderAt (polynomialQuotient p q) w = (p.rootMultiplicity w : ℕ∞) := by
  obtain ⟨H, hfactor, hH⟩ := root_factor_nonvanishing p hp w
  apply (polynomialQuotient_analyticAt p q w hq).analyticOrderAt_eq_natCast.mpr
  refine ⟨polynomialQuotient H q, polynomialQuotient_analyticAt H q w hq, div_ne_zero hH hq, ?_⟩
  apply Filter.Eventually.of_forall
  intro z
  have heval : p.eval z = (z - w) ^ p.rootMultiplicity w * H.eval z := by
    calc
      p.eval z = ((Polynomial.X - Polynomial.C w) ^ p.rootMultiplicity w * H).eval z :=
        congrArg (Polynomial.eval z) hfactor
      _ = _ := by simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
  dsimp [polynomialQuotient]
  rw [heval]
  simp only [mul_div_assoc]

theorem analyticOrderAt_polynomial_eval (p : Polynomial ℂ) (w : ℂ) (hp : p ≠ 0) :
    analyticOrderAt (fun z => p.eval z) w = (p.rootMultiplicity w : ℕ∞) := by
  have heq : polynomialQuotient p 1 = fun z => p.eval z := by
    funext z
    simp only [polynomialQuotient, Polynomial.eval_one, div_one]
  have hc := analyticOrderAt_polynomialQuotient p 1 w hp (by simp)
  rw [heq] at hc
  exact hc

theorem meromorphicOrderAt_polynomialQuotient (p q : Polynomial ℂ) (w : ℂ)
    (hp : p ≠ 0) (hq : q.eval w ≠ 0) :
    meromorphicOrderAt (polynomialQuotient p q) w = (p.rootMultiplicity w : ℤ) := by
  rw [(polynomialQuotient_analyticAt p q w hq).meromorphicOrderAt_eq,
    analyticOrderAt_polynomialQuotient p q w hp hq]
  simp

theorem meromorphicOrderAt_polynomial_eval (p : Polynomial ℂ) (w : ℂ) (hp : p ≠ 0) :
    meromorphicOrderAt (fun z => p.eval z) w = (p.rootMultiplicity w : ℤ) := by
  have heq : polynomialQuotient p 1 = fun z => p.eval z := by
    funext z
    simp only [polynomialQuotient, Polynomial.eval_one, div_one]
  have hc := meromorphicOrderAt_polynomialQuotient p 1 w hp (by simp)
  rw [heq] at hc
  exact hc

theorem polynomial_eval_eventually_ne_zero (q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    ∀ᶠ z in 𝓝 w, q.eval z ≠ 0 :=
  (polynomial_eval_analyticAt q w).continuousAt.eventually (eventually_ne_nhds hq)

theorem polynomialQuotient_value_of_pencil_root (f q : Polynomial ℂ) (t0 w : ℂ)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    polynomialQuotient f q w = t0 := by
  apply (div_eq_iff hq).mpr
  apply sub_eq_zero.mp
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hroot

theorem polynomialQuotient_sub_const_eventually (f q : Polynomial ℂ) (t0 w : ℂ)
    (hq : q.eval w ≠ 0) :
    (fun z => polynomialQuotient f q z - t0) =ᶠ[𝓝 w]
      polynomialQuotient (f - Polynomial.C t0 * q) q := by
  filter_upwards [polynomial_eval_eventually_ne_zero q w hq] with z hz
  dsimp [polynomialQuotient]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp

theorem analyticOrderAt_pencil_value_difference (f q : Polynomial ℂ) (t0 w : ℂ)
    (hP : f - Polynomial.C t0 * q ≠ 0)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    analyticOrderAt (fun z => polynomialQuotient f q z - polynomialQuotient f q w) w =
      ((f - Polynomial.C t0 * q).rootMultiplicity w : ℕ∞) := by
  rw [polynomialQuotient_value_of_pencil_root f q t0 w hroot hq,
    analyticOrderAt_congr (polynomialQuotient_sub_const_eventually f q t0 w hq)]
  exact analyticOrderAt_polynomialQuotient _ q w hP hq

theorem meromorphicOrderAt_pencil_value_difference (f q : Polynomial ℂ) (t0 w : ℂ)
    (hP : f - Polynomial.C t0 * q ≠ 0)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    meromorphicOrderAt (fun z => polynomialQuotient f q z - polynomialQuotient f q w) w =
      ((f - Polynomial.C t0 * q).rootMultiplicity w : ℤ) := by
  rw [polynomialQuotient_value_of_pencil_root f q t0 w hroot hq,
    meromorphicOrderAt_congr ((polynomialQuotient_sub_const_eventually f q t0 w hq).filter_mono
      nhdsWithin_le_nhds)]
  exact meromorphicOrderAt_polynomialQuotient _ q w hP hq

theorem polynomialQuotient_hasDerivAt (f q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    HasDerivAt (polynomialQuotient f q)
      ((criticalPolynomial f q).eval w / (q.eval w) ^ 2) w := by
  simpa only [polynomialQuotient, criticalPolynomial, Polynomial.eval_sub, Polynomial.eval_mul] using!
    (f.hasDerivAt w).fun_div (q.hasDerivAt w) hq

theorem polynomialQuotient_deriv_eq (f q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    deriv (polynomialQuotient f q) w = (criticalPolynomial f q).eval w / (q.eval w) ^ 2 :=
  (polynomialQuotient_hasDerivAt f q w hq).deriv

theorem polynomialQuotient_deriv_eventually (f q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    deriv (polynomialQuotient f q) =ᶠ[𝓝 w] polynomialQuotient (criticalPolynomial f q) (q ^ 2) := by
  filter_upwards [polynomial_eval_eventually_ne_zero q w hq] with z hz
  rw [polynomialQuotient_deriv_eq f q z hz]
  simp only [polynomialQuotient, Polynomial.eval_pow]

/-- The actual complex derivative of the rational map has analytic order e-1;
this is not only a statement about a selected formal numerator. -/
theorem analyticOrderAt_pencil_derivative (f q : Polynomial ℂ) (t0 w : ℂ)
    (hP : f - Polynomial.C t0 * q ≠ 0)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    analyticOrderAt (deriv (polynomialQuotient f q)) w =
      ((f - Polynomial.C t0 * q).rootMultiplicity w - 1 : ℕ) := by
  obtain ⟨he, hcritical, hmult⟩ := pencil_critical_rootMultiplicity f q t0 w hP hroot hq
  rw [analyticOrderAt_congr (polynomialQuotient_deriv_eventually f q w hq),
    analyticOrderAt_polynomialQuotient _ _ w hcritical (by simpa only [Polynomial.eval_pow] using pow_ne_zero 2 hq),
    hmult]

theorem meromorphicOrderAt_pencil_derivative (f q : Polynomial ℂ) (t0 w : ℂ)
    (hP : f - Polynomial.C t0 * q ≠ 0)
    (hroot : (f - Polynomial.C t0 * q).eval w = 0) (hq : q.eval w ≠ 0) :
    meromorphicOrderAt (deriv (polynomialQuotient f q)) w =
      (((f - Polynomial.C t0 * q).rootMultiplicity w - 1 : ℕ) : ℤ) := by
  obtain ⟨he, hcritical, hmult⟩ := pencil_critical_rootMultiplicity f q t0 w hP hroot hq
  rw [meromorphicOrderAt_congr ((polynomialQuotient_deriv_eventually f q w hq).filter_mono
    nhdsWithin_le_nhds), meromorphicOrderAt_polynomialQuotient _ _ w hcritical
      (by simpa only [Polynomial.eval_pow] using pow_ne_zero 2 hq), hmult]

end NLALocalRamification

end

/-! Characteristic discriminants equal the full squared root-difference product, with repeated roots. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators

noncomputable def rootVandermondeProduct {n : ℕ} (eigenvals : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j, if i < j then eigenvals i - eigenvals j else 1

/-- The manuscript's squared root-difference product, including multiplicities. -/
noncomputable def rootDifferenceDiscriminant {n : ℕ} (eigenvals : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j, if i < j then (eigenvals i - eigenvals j) ^ 2 else 1

theorem rootDifferenceDiscriminant_eq_square {n : ℕ} (eigenvals : Fin n → ℂ) :
    rootDifferenceDiscriminant eigenvals = (rootVandermondeProduct eigenvals) ^ 2 := by
  simp only [rootDifferenceDiscriminant, rootVandermondeProduct, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

theorem ordered_pair_sign (n : ℕ) :
    (∏ i : Fin n, ∏ j : Fin n, if i < j then (-1 : ℂ) else 1) = (-1 : ℂ) ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [Fin.prod_univ_succ, Nat.choose_succ_succ, pow_add, mul_comm] using
      congrArg (fun z : ℂ => (-1 : ℂ) ^ n * z) ih

theorem lower_root_product {n : ℕ} (eigenvals : Fin n → ℂ) :
    (∏ i, ∏ j, if j < i then eigenvals i - eigenvals j else 1) =
      (-1 : ℂ) ^ n.choose 2 * rootVandermondeProduct eigenvals := by
  rw [Finset.prod_comm]
  have hPair (i j : Fin n) : (if i < j then eigenvals j - eigenvals i else 1) =
      (if i < j then (-1 : ℂ) else 1) * (if i < j then eigenvals i - eigenvals j else 1) := by
    split_ifs <;> ring
  simp_rw [hPair, Finset.prod_mul_distrib]
  rw [ordered_pair_sign]
  rfl

theorem off_diagonal_root_product {n : ℕ} (eigenvals : Fin n → ℂ) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, (eigenvals i - eigenvals j)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * rootDifferenceDiscriminant eigenvals := by
  have hErase (i : Fin n) : (Finset.univ : Finset (Fin n)).erase i = Finset.univ.filter (fun j => j ≠ i) := by
    ext j
    simp
  have hPair (i j : Fin n) : (if j ≠ i then eigenvals i - eigenvals j else 1) =
      (if i < j then eigenvals i - eigenvals j else 1) *
        (if j < i then eigenvals i - eigenvals j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
    · simp
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  simp_rw [hErase, Finset.prod_filter, hPair, Finset.prod_mul_distrib]
  change rootVandermondeProduct eigenvals * (∏ i, ∏ j, if j < i then eigenvals i - eigenvals j else 1) = _
  rw [lower_root_product, rootDifferenceDiscriminant_eq_square, Nat.choose_two_right]
  ring

theorem diagonal_charpoly_discriminant {n : ℕ} (hn : 1 ≤ n) (eigenvals : Fin n → ℂ) :
    (Matrix.diagonal eigenvals).charpoly.discr = rootDifferenceDiscriminant eigenvals := by
  let P := (Matrix.diagonal eigenvals).charpoly
  have hDegree : P.natDegree = n := by simp [P]
  have hBound : P.derivative.natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_derivative, hDegree]
  have hFact : P = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i)) := Matrix.charpoly_diagonal eigenvals
  have hResultantProduct := Polynomial.resultant_prod_left (Finset.univ : Finset (Fin n))
    (fun i => Polynomial.X - Polynomial.C (eigenvals i)) P.derivative (n - 1) (by simp) hBound
  have hResultant : Polynomial.resultant P P.derivative n (n - 1) = ∏ i, P.derivative.eval (eigenvals i) := by
    calc
      _ = ∏ i, Polynomial.resultant (Polynomial.X - Polynomial.C (eigenvals i)) P.derivative
          (Polynomial.X - Polynomial.C (eigenvals i)).natDegree (n - 1) := by
        have h := hResultantProduct
        rw [← hFact, hDegree] at h
        exact h
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        simpa only [Polynomial.natDegree_X_sub_C] using
          Polynomial.resultant_X_sub_C_left P.derivative (n - 1) (eigenvals i) hBound
  have hDeriv (i : Fin n) : P.derivative.eval (eigenvals i) =
      ∏ j ∈ Finset.univ.erase i, (eigenvals i - eigenvals j) := by
    exact charpoly_derivative_eval_eigenvalue (Matrix.diagonal eigenvals) 1 1 eigenvals
      (by simp) (by simp) i
  have hProduct : (∏ i, P.derivative.eval (eigenvals i)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * rootDifferenceDiscriminant eigenvals := by
    simp_rw [hDeriv]
    exact off_diagonal_root_product eigenvals
  have hPositive : 0 < P.degree := by
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (show 0 < P.natDegree by omega)
  have hRelation := Polynomial.resultant_deriv hPositive
  have hLeading : P.leadingCoeff = 1 := (Matrix.diagonal eigenvals).charpoly_monic.leadingCoeff
  simp only [hDegree, hLeading, mul_one] at hRelation
  rw [hResultant, hProduct] at hRelation
  have hSign : (-1 : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hSign hRelation).symm

/-- No diagonalizability or simplicity is needed: a full root factorization
with repeated entries suffices to identify the exact manuscript discriminant. -/
theorem charpoly_discriminant_eq_root_differences {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (eigenvals : Fin n → ℂ)
    (hFactor : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i))) :
    B.charpoly.discr = rootDifferenceDiscriminant eigenvals := by
  have hSame : B.charpoly = (Matrix.diagonal eigenvals).charpoly := by
    rw [hFactor, Matrix.charpoly_diagonal]
  rw [hSame]
  exact diagonal_charpoly_discriminant hn eigenvals

theorem pencilDiscriminantPolynomial_eq_root_differences {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) (eigenvals : Fin n → ℂ)
    (hFactor : (B + t • outerProduct u v).charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i))) :
    (pencilDiscriminantPolynomial B u v).eval t = rootDifferenceDiscriminant eigenvals := by
  rw [pencilDiscriminantPolynomial_eval hn]
  exact charpoly_discriminant_eq_root_differences hn _ eigenvals hFactor

/-- Fundamental-theorem-of-algebra enumeration includes multiplicities and
does not require that the matrix possess an eigenbasis. This is a mathematical
witness, not a root-computation program or an additional algorithmic oracle. -/
theorem exists_charpoly_root_factorization {n : ℕ} (B : CMatrix n) :
    ∃ eigenvals : Fin n → ℂ,
      B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i)) := by
  classical
  let roots := B.charpoly.roots
  have hCard : Fintype.card roots = n := by
    rw [Multiset.card_coe]
    exact (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots.symm.trans (by simp)
  let e : Fin n ≃ roots := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => (e i : ℂ), ?_⟩
  calc
    B.charpoly = (roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
      (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic
    _ = ∏ z : roots, (Polynomial.X - Polynomial.C (z : ℂ)) := by
      rw [← Multiset.map_univ roots (fun z => Polynomial.X - Polynomial.C z)]
      rfl
    _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (e i : ℂ)) :=
      e.prod_comp (fun z : roots => Polynomial.X - Polynomial.C (z : ℂ)) |>.symm

theorem exists_pencil_discriminant_root_differences {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) :
    ∃ eigenvals : Fin n → ℂ,
      (B + t • outerProduct u v).charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i)) ∧
      (pencilDiscriminantPolynomial B u v).eval t = rootDifferenceDiscriminant eigenvals := by
  obtain ⟨eigenvals, hFactor⟩ := exists_charpoly_root_factorization (B + t • outerProduct u v)
  exact ⟨eigenvals, hFactor, pencilDiscriminantPolynomial_eq_root_differences hn B u v t eigenvals hFactor⟩

end DeterministicSpectralRegularisation

/-! Actual sign-program exact and uniform unknown-phase observed-vector conclusions. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def finiteCoefficientExtension {m n : ℕ} (c : Fin n → Fin m → ℂ) (j i : ℕ) : ℂ :=
  if hj : j < n then if hi : i < m then c ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0

def finiteWeightExtension {m : ℕ} (w : Fin m → ℝ) (i : ℕ) : ℝ :=
  if hi : i < m then w ⟨i, hi⟩ else 0

theorem range_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range n, f j) = ∑ j : Fin n, f j := by
  symm
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

/-- Explicit input representation: ordinary memory words for weights and the
real/imaginary parts of both coefficient tables; no cached moments are inputs. -/
structure EncodedSignInputs {m n : ℕ} (weights : Fin m → ℝ)
    (left right : Fin n → Fin m → ℂ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  coordinates : s.indices 12 = n
  weights : ∀ i : Fin m, s.memory (8 * i.val + 7) = weights i
  left : ∀ (j : Fin n) (i : Fin m),
    s.memory (outerCoefficientBase m + 2 * m * j.val + 2 * i.val) = (left j i).re ∧
    s.memory (outerCoefficientBase m + 2 * m * j.val + 2 * i.val + 1) = (left j i).im
  right : ∀ (j : Fin n) (i : Fin m),
    s.memory (twoPassRightBase m n + 2 * m * j.val + 2 * i.val) = (right j i).re ∧
    s.memory (twoPassRightBase m n + 2 * m * j.val + 2 * i.val + 1) = (right j i).im

/-- This list is read mathematically from the actual generated source signs.
It is used to reuse the existing sign-analysis lemmas; it is not a second
selection procedure or an additional instruction-cost claim. -/
noncomputable def storedMemorySignList (n : ℕ) (memory : ℕ → ℝ) (base : ℕ) : List Bool :=
  List.ofFn (fun j : Fin n => decide (memory (base + j.val) = 1))

theorem storedMemorySignList_length (n : ℕ) (memory : ℕ → ℝ) (base : ℕ) :
    (storedMemorySignList n memory base).length = n := by simp [storedMemorySignList]

theorem storedMemorySignList_entry (n : ℕ) (memory : ℕ → ℝ) (base : ℕ)
    (hSigns : ∀ j < n, memory (base + j) = 1 ∨ memory (base + j) = -1) (j : Fin n) :
    listSignVector (storedMemorySignList n memory base) j = (memory (base + j.val) : ℂ) := by
  rcases hSigns j j.isLt with h | h <;> simp [listSignVector, storedMemorySignList, h] <;> norm_num

theorem storedMemorySignList_form {m n : ℕ} (memory : ℕ → ℝ) (base : ℕ)
    (hSigns : ∀ j < n, memory (base + j) = 1 ∨ memory (base + j) = -1)
    (coeffs : Fin n → Fin m → ℂ) (i : Fin m) :
    signedFormSum (storedMemorySignList n memory base) (List.ofFn coeffs) i =
      ∑ j : Fin n, (memory (base + j.val) : ℂ) * coeffs j i := by
  rw [signedFormSum_ofFn _ (storedMemorySignList_length n memory base)]
  apply Finset.sum_congr rfl
  intro j _
  rw [storedMemorySignList_entry n memory base hSigns j]

theorem storedScaledPair_left_eq_list (m n D : ℕ) (memory : ℕ → ℝ)
    (h : StoredScaledPair m n D memory)
    (hSigns : ∀ j < n, memory (twoPassLeftBase m n + j) = 1 ∨ memory (twoPassLeftBase m n + j) = -1) :
    storedOutputDirection n memory (scaledOutputBase m n) =
      scaledListSignDirection (storedMemorySignList n memory (twoPassLeftBase m n)) (D : ℝ) := by
  ext j
  simp only [storedOutputDirection, scaledListSignDirection, PiLp.toLp_apply]
  rw [storedMemorySignList_entry n memory _ hSigns j, h.left j j.isLt]
  push_cast
  rfl

theorem storedScaledPair_right_eq_list (m n D : ℕ) (memory : ℕ → ℝ)
    (h : StoredScaledPair m n D memory)
    (hSigns : ∀ j < n, memory (outerSignBase m n + j) = 1 ∨ memory (outerSignBase m n + j) = -1) :
    storedOutputDirection n memory (scaledOutputBase m n + n) =
      scaledListSignDirection (storedMemorySignList n memory (outerSignBase m n)) (D : ℝ) := by
  ext j
  simp only [storedOutputDirection, scaledListSignDirection, PiLp.toLp_apply]
  rw [storedMemorySignList_entry n memory _ hSigns j, h.right j j.isLt]
  push_cast
  rfl

structure ComputedSignDirections {m n : ℕ} (dyadic : Bool) (weights : Fin m → ℝ)
    (left right : Fin n → Fin m → ℂ) (memory : ℕ → ℝ) (k : ℕ) : Prop where
  witness : scalingWitness dyadic n k
  scaled : StoredScaledPair m n (scalingDenominator dyadic n k) memory
  leftSigns : ∀ j < n, memory (twoPassLeftBase m n + j) = 1 ∨ memory (twoPassLeftBase m n + j) = -1
  rightSigns : ∀ j < n, memory (outerSignBase m n + j) = 1 ∨ memory (outerSignBase m n + j) = -1
  entries : ∀ j : Fin n,
    (storedOutputDirection n memory (scaledOutputBase m n) j = 1 / (scalingDenominator dyadic n k : ℂ) ∨
      storedOutputDirection n memory (scaledOutputBase m n) j = -(1 / (scalingDenominator dyadic n k : ℂ))) ∧
    (storedOutputDirection n memory (scaledOutputBase m n + n) j = 1 / (scalingDenominator dyadic n k : ℂ) ∨
      storedOutputDirection n memory (scaledOutputBase m n + n) j = -(1 / (scalingDenominator dyadic n k : ℂ)))
  normLeft : ‖storedOutputDirection n memory (scaledOutputBase m n)‖ ≤ (if dyadic then 1 / 2 else 1)
  normRight : ‖storedOutputDirection n memory (scaledOutputBase m n + n)‖ ≤ (if dyadic then 1 / 2 else 1)
  retained : (∑ i, weights i) / 25 ≤ ∑ i,
    if ((∑ j, Complex.normSq (left j i)) ≤ 4 * Complex.normSq
        (∑ j : Fin n, (memory (twoPassLeftBase m n + j.val) : ℂ) * left j i)) ∧
      ((∑ j, Complex.normSq (right j i)) ≤ 4 * Complex.normSq
        (∑ j : Fin n, (memory (outerSignBase m n + j.val) : ℂ) * right j i)) then weights i else 0

theorem computationalSignDirections_instruction_bound (dyadic : Bool) (m n t : ℕ)
    (hn : 1 ≤ n) (hmn : m ≤ n)
    (ht : t ≤ n * (972 * m + 168) + 253 * m + 116 +
      (if dyadic then 56 * n + 18 else 14 * n + 36)) : t ≤ 1700 * n ^ 2 := by
  have hProd : n * m ≤ n ^ 2 := by nlinarith
  have hN : n ≤ n ^ 2 := by nlinarith
  have hOne : 1 ≤ n ^ 2 := by nlinarith
  cases dyadic <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> nlinarith

/-- A certificate is obtained from an actual trace of the fixed program and
raw encoded inputs. The n-squared bound includes the empty-population case. -/
theorem computationalSignDirections_execute {m n : ℕ} (dyadic : Bool)
    (weights : Fin m → ℝ) (left right : Fin n → Fin m → ℂ) (s : MachineState)
    (hn : 1 ≤ n) (hmn : m ≤ n) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs weights left right s)
    (hWeights : ∀ i, 0 ≤ weights i)
    (hLeft : ∀ i, 0 < ∑ j, Complex.normSq (left j i))
    (hRight : ∀ i, 0 < ∑ j, Complex.normSq (right j i)) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram dyadic) t s = some final ∧ Halted (scaledTwoPassProgram dyadic) final ∧
      ComputedSignDirections dyadic weights left right final.memory k ∧ t ≤ 1700 * n ^ 2 := by
  obtain ⟨k, t, final, he, hh, hScaled, hk, hL, hR, hMass, hOutside, hCount, hLimit, hMeta, ht⟩ :=
    scaledTwoPassProgram_correct dyadic m n (finiteWeightExtension weights)
      (finiteCoefficientExtension left) (finiteCoefficientExtension right) s hpc
      hInput.dimension hInput.coordinates hn
      (by intro i hi; simpa [finiteWeightExtension, hi] using hInput.weights ⟨i, hi⟩)
      (by intro i hi; simpa [finiteWeightExtension, hi] using hWeights ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hLeft ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hRight ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.left ⟨j, hj⟩ ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.right ⟨j, hj⟩ ⟨i, hi⟩)
  have hBounds := storedScaledPair_direction_bounds dyadic m n k final.memory hn hk hScaled hL hR
  refine ⟨k, t, final, he, hh, ⟨hk, hScaled, hL, hR, hBounds.1, hBounds.2.1, hBounds.2.2, ?_⟩,
    computationalSignDirections_instruction_bound dyadic m n t hn hmn ht⟩
  simpa only [storedTwoPassMass, range_sum_eq_fin_sum, finiteWeightExtension,
    finiteCoefficientExtension, Fin.isLt, ↓reduceDIte] using hMass


theorem scaledListSignDirection_nat_coe {n : ℕ} (signs : List Bool) :
    (scaledListSignDirection signs (n : ℝ) : Fin n → ℂ) = signDirection signs := by
  funext j
  simp [scaledListSignDirection, signDirection]

def exactStoredGood {n : ℕ} (X W : CMatrix n) (memory : ℕ → ℝ) (i : Fin n) : Prop :=
  ((∑ j, Complex.normSq (W i j)) ≤ 4 * Complex.normSq
      (∑ j : Fin n, (memory (twoPassLeftBase n n + j.val) : ℂ) * W i j)) ∧
    ((∑ j, Complex.normSq (X j i)) ≤ 4 * Complex.normSq
      (∑ j : Fin n, (memory (outerSignBase n n + j.val) : ℂ) * X j i))

theorem computed_exact_projector_overlap {n : ℕ} (hn : 1 ≤ n) (X W : CMatrix n)
    (weights : Fin n → ℝ) (memory : ℕ → ℝ) (k : ℕ)
    (h : ComputedSignDirections false weights (fun j i => W i j) (fun j i => X j i) memory k)
    (i : Fin n) (hGood : exactStoredGood X W memory i) :
    ‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2) ≤
      ‖projectorOverlap (basisProjector X W i)
        (storedOutputDirection n memory (scaledOutputBase n n))
        (storedOutputDirection n memory (scaledOutputBase n n + n))‖ := by
  let ls := storedMemorySignList n memory (twoPassLeftBase n n)
  let rs := storedMemorySignList n memory (outerSignBase n n)
  have hLF : signedFormSum ls (leftSignCoefficients W) i =
      ∑ j : Fin n, (memory (twoPassLeftBase n n + j.val) : ℂ) * W i j := by
    simpa only [ls, leftSignCoefficients] using
      storedMemorySignList_form memory (twoPassLeftBase n n) h.leftSigns (fun j i => W i j) i
  have hRF : signedFormSum rs (rightSignCoefficients X) i =
      ∑ j : Fin n, (memory (outerSignBase n n + j.val) : ℂ) * X j i := by
    simpa only [rs, rightSignCoefficients] using
      storedMemorySignList_form memory (outerSignBase n n) h.rightSigns (fun j i => X j i) i
  have hPN : ‖basisProjector X W i‖ ^ 2 =
      (∑ j, Complex.normSq (W i j)) * (∑ j, Complex.normSq (X j i)) := by
    rw [basisProjector_square_norm]
    simp only [Complex.normSq_eq_norm_sq]
    ring
  have hProduct : ‖basisProjector X W i‖ ^ 2 / 16 ≤
      Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
        Complex.normSq (signedFormSum rs (rightSignCoefficients X) i) := by
    have hMul := mul_le_mul hGood.1 hGood.2
      (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Complex.normSq_nonneg _))
    rw [← hLF, ← hRF] at hMul
    rw [hPN]
    nlinarith
  have hBound := signDirection_overlap_lower hn X W i ls rs
    (storedMemorySignList_length n memory _) (storedMemorySignList_length n memory _) hProduct
  have hLeft := storedScaledPair_left_eq_list n n n memory h.scaled h.leftSigns
  have hRight := storedScaledPair_right_eq_list n n n memory h.scaled h.rightSigns
  rw [hLeft, hRight]
  simpa only [scaledListSignDirection_nat_coe] using hBound

/-- Operational exact-vector assertion of Lemma 2.2, given the explicit stored
coefficient/weight encoding. This does not charge construction of a supplied
inverse basis or its encoding from an arbitrary matrix representation. -/
theorem computational_exact_sign_directions {n : ℕ} (hn : 1 ≤ n)
    (X W : CMatrix n) (hWX : W * X = 1) (weights : Fin n → ℝ)
    (hWeights : ∀ i, 0 ≤ weights i) (s : MachineState) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs weights (fun j i => W i j) (fun j i => X j i) s) :
    ∃ (t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram false) t s = some final ∧ Halted (scaledTwoPassProgram false) final ∧
      (∀ j : Fin n,
        (storedOutputDirection n final.memory (scaledOutputBase n n) j = 1 / (n : ℂ) ∨
          storedOutputDirection n final.memory (scaledOutputBase n n) j = -(1 / (n : ℂ))) ∧
        (storedOutputDirection n final.memory (scaledOutputBase n n + n) j = 1 / (n : ℂ) ∨
          storedOutputDirection n final.memory (scaledOutputBase n n + n) j = -(1 / (n : ℂ)))) ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n)‖ ≤ 1 ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n + n)‖ ≤ 1 ∧
      ((∑ i, weights i) / 25 ≤ ∑ i, if ‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2) ≤
        ‖projectorOverlap (basisProjector X W i)
          (storedOutputDirection n final.memory (scaledOutputBase n n))
          (storedOutputDirection n final.memory (scaledOutputBase n n + n))‖ then weights i else 0) ∧
      t ≤ 1700 * n ^ 2 := by
  obtain ⟨k, t, final, he, hh, h, ht⟩ := computationalSignDirections_execute false weights
    (fun j i => W i j) (fun j i => X j i) s hn le_rfl hpc hInput hWeights
    (fun i => by simpa [signEnergy, leftSignCoefficients, List.sum_ofFn] using
      (basis_sign_energies_pos X W hWX i).1)
    (fun i => by simpa [signEnergy, rightSignCoefficients, List.sum_ofFn] using
      (basis_sign_energies_pos X W hWX i).2)
  refine ⟨t, final, he, hh, h.entries, h.normLeft, h.normRight, ?_, ht⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases hGood : exactStoredGood X W final.memory i
  · have hOverlap := computed_exact_projector_overlap hn X W weights final.memory k h i hGood
    simp only [exactStoredGood] at hGood
    simp [hGood, hOverlap]
  · simp only [exactStoredGood] at hGood
    simp only [ite_eq_right hGood]
    split_ifs <;> first | exact hWeights i | exact le_rfl


def observedStoredGood {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n))
    (memory : ℕ → ℝ) (base : ℕ) (i : Fin m) : Prop :=
  (∑ j, Complex.normSq (star (observed i j))) ≤ 4 * Complex.normSq
    (∑ j : Fin n, (memory (base + j.val) : ℂ) * star (observed i j))

theorem observedStoredGood_score {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n))
    (memory : ℕ → ℝ) (base : ℕ) (hSigns : ∀ j < n, memory (base + j) = 1 ∨ memory (base + j) = -1)
    (i : Fin m) (hEnergy : 0 < signEnergy (observedSignCoefficients observed) i)
    (hGood : observedStoredGood observed memory base i) :
    (1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum (storedMemorySignList n memory base)
      (observedSignCoefficients observed) i) / signEnergy (observedSignCoefficients observed) i := by
  have hForm := storedMemorySignList_form memory base hSigns (fun j i => star (observed i j)) i
  change signedFormSum _ (observedSignCoefficients observed) i = _ at hForm
  have hE : signEnergy (observedSignCoefficients observed) i = ∑ j, Complex.normSq (star (observed i j)) := by
    simp [signEnergy, observedSignCoefficients, List.sum_ofFn]
  apply (le_div_iff₀ hEnergy).mpr
  rw [hForm, hE]
  change (∑ j, Complex.normSq (star (observed i j))) ≤ _ at hGood
  linarith

theorem stored_observed_actual_overlap {m n : ℕ} (hn : 1 ≤ n)
    (observed : Fin m → EuclideanSpace ℂ (Fin n)) (memory : ℕ → ℝ) (source destination k : ℕ)
    (hk : scalingWitness true n k)
    (hSigns : ∀ j < n, memory (source + j) = 1 ∨ memory (source + j) = -1)
    (hOutput : storedOutputDirection n memory destination =
      scaledListSignDirection (storedMemorySignList n memory source) (2 * (2 ^ k : ℝ)))
    (i : Fin m) (actual : EuclideanSpace ℂ (Fin n)) (θ : ℂ)
    (hActual : ‖actual‖ = 1) (hTheta : ‖θ‖ = 1)
    (hClose : ‖observed i - θ • actual‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (hEnergy : 0 < signEnergy (observedSignCoefficients observed) i)
    (hGood : observedStoredGood observed memory source i) :
    (1 / (16 * (2 ^ k : ℝ)) : ℝ) ≤ ‖inner ℂ actual (storedOutputDirection n memory destination)‖ := by
  have hCover : (n : ℝ) ≤ (2 ^ k : ℝ) ^ 2 := by exact_mod_cast hk.1
  have hUpper : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk.2.2.2
  rw [hOutput]
  exact observed_sign_actual_overlap hn observed i actual θ (2 ^ k : ℝ) (by positivity)
    hCover hUpper hActual hTheta hClose (storedMemorySignList n memory source)
    (storedMemorySignList_length n memory source)
    (observedStoredGood_score observed memory source hSigns i hEnergy hGood)

/-- The machine output is fixed before the quantified true families and their
individual phases. Complex coordinates are embeddings of real output words. -/
structure ObservedProgramDirections {m n : ℕ}
    (left right : Fin m → EuclideanSpace ℂ (Fin n)) (memory : ℕ → ℝ) (k : ℕ) : Prop where
  witness : scalingWitness true n k
  entries : ∀ j : Fin n,
    (storedOutputDirection n memory (scaledOutputBase m n) j = 1 / ((2 * 2 ^ k : ℕ) : ℂ) ∨
      storedOutputDirection n memory (scaledOutputBase m n) j = -(1 / ((2 * 2 ^ k : ℕ) : ℂ))) ∧
    (storedOutputDirection n memory (scaledOutputBase m n + n) j = 1 / ((2 * 2 ^ k : ℕ) : ℂ) ∨
      storedOutputDirection n memory (scaledOutputBase m n + n) j = -(1 / ((2 * 2 ^ k : ℕ) : ℂ)))
  normLeft : ‖storedOutputDirection n memory (scaledOutputBase m n)‖ ≤ 1 / 2
  normRight : ‖storedOutputDirection n memory (scaledOutputBase m n + n)‖ ≤ 1 / 2
  worksForActualFamilies : ∀ (actualL actualR : Fin m → EuclideanSpace ℂ (Fin n)),
    (∀ i, ‖actualL i‖ = 1) → (∀ i, ‖actualR i‖ = 1) →
    (∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2)) →
    (∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2)) →
    (m : ℝ) / 25 ≤ ∑ i : Fin m, if
      ((1 / (16 * (2 ^ k : ℝ)) : ℝ) ≤
        ‖inner ℂ (actualL i) (storedOutputDirection n memory (scaledOutputBase m n))‖) ∧
      ((1 / (16 * (2 ^ k : ℝ)) : ℝ) ≤
        ‖inner ℂ (actualR i) (storedOutputDirection n memory (scaledOutputBase m n + n))‖)
      then (1 : ℝ) else 0

/-- Uniform observed-vector assertion: inputs and the complete actual trace
use only the observations, raw coefficient words and unit weights. Positive
observed energies follow from any family satisfying the later accuracy premise. -/
theorem computational_observed_sign_directions {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    (left right : Fin m → EuclideanSpace ℂ (Fin n)) (s : MachineState) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) s)
    (hLeft : ∀ i, 0 < signEnergy (observedSignCoefficients left) i)
    (hRight : ∀ i, 0 < signEnergy (observedSignCoefficients right) i) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram true) t s = some final ∧ Halted (scaledTwoPassProgram true) final ∧
      ObservedProgramDirections left right final.memory k ∧ t ≤ 1700 * n ^ 2 := by
  classical
  obtain ⟨k, t, final, he, hh, h, ht⟩ := computationalSignDirections_execute true
    (fun _ : Fin m => (1 : ℝ)) (fun j i => star (left i j)) (fun j i => star (right i j))
    s hn hmn hpc hInput (fun _ => by norm_num)
    (fun i => by simpa [signEnergy, observedSignCoefficients, List.sum_ofFn] using hLeft i)
    (fun i => by simpa [signEnergy, observedSignCoefficients, List.sum_ofFn] using hRight i)
  refine ⟨k, t, final, he, hh, ⟨h.witness, h.entries, h.normLeft, h.normRight, ?_⟩, ht⟩
  intro actualL actualR hUnitL hUnitR hPhaseL hPhaseR
  have hOutputL : storedOutputDirection n final.memory (scaledOutputBase m n) =
      scaledListSignDirection (storedMemorySignList n final.memory (twoPassLeftBase m n))
        (2 * (2 ^ k : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      storedScaledPair_left_eq_list m n (2 * 2 ^ k) final.memory h.scaled h.leftSigns
  have hOutputR : storedOutputDirection n final.memory (scaledOutputBase m n + n) =
      scaledListSignDirection (storedMemorySignList n final.memory (outerSignBase m n))
        (2 * (2 ^ k : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      storedScaledPair_right_eq_list m n (2 * 2 ^ k) final.memory h.scaled h.rightSigns
  have hMass : (m : ℝ) / 25 ≤ ∑ i : Fin m, if
      observedStoredGood left final.memory (twoPassLeftBase m n) i ∧
        observedStoredGood right final.memory (outerSignBase m n) i then (1 : ℝ) else 0 := by
    simpa [observedStoredGood] using h.retained
  refine hMass.trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases hGood : observedStoredGood left final.memory (twoPassLeftBase m n) i ∧
      observedStoredGood right final.memory (outerSignBase m n) i
  · obtain ⟨θL, hThetaL, hCloseL⟩ := hPhaseL i
    obtain ⟨θR, hThetaR, hCloseR⟩ := hPhaseR i
    have hOverlapL := stored_observed_actual_overlap hn left final.memory (twoPassLeftBase m n)
      (scaledOutputBase m n) k h.witness h.leftSigns hOutputL i (actualL i) θL
      (hUnitL i) hThetaL hCloseL (hLeft i) hGood.1
    have hOverlapR := stored_observed_actual_overlap hn right final.memory (outerSignBase m n)
      (scaledOutputBase m n + n) k h.witness h.rightSigns hOutputR i (actualR i) θR
      (hUnitR i) hThetaR hCloseR (hRight i) hGood.2
    simp only [ite_eq_left hGood, ite_eq_left (And.intro hOverlapL hOverlapR)]
    exact le_rfl
  · simp only [ite_eq_right hGood]
    split_ifs <;> norm_num

/-- Source accuracy supplies the nonzero-energy assumptions; no phase or true
vector is supplied to the program. Its output still works uniformly for every
admissible family, as recorded by ObservedProgramDirections. -/
theorem computational_observed_sign_directions_from_accuracy {m n : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) (left right actualL actualR : Fin m → EuclideanSpace ℂ (Fin n))
    (hUnitL : ∀ i, ‖actualL i‖ = 1) (hUnitR : ∀ i, ‖actualR i‖ = 1)
    (hPhaseL : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (hPhaseR : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (s : MachineState) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) s) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram true) t s = some final ∧ Halted (scaledTwoPassProgram true) final ∧
      ObservedProgramDirections left right final.memory k ∧ t ≤ 1700 * n ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSmall : (1 / (100 * (n : ℝ) ^ 2) : ℝ) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * (n : ℝ) ^ 2)).mpr
    nlinarith
  apply computational_observed_sign_directions hn hmn left right s hpc hInput
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseL i
    exact observed_sign_energy_pos_from_phase left i (actualL i) θ _ (hUnitL i) hTheta hClose hSmall
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseR i
    exact observed_sign_energy_pos_from_phase right i (actualR i) θ _ (hUnitR i) hTheta hClose hSmall

end DeterministicSpectralRegularisation

/-! Exact stationary/moving discriminant factorization and additive parameter orders. -/

noncomputable section

namespace NLADiscriminantProduct

open Polynomial

theorem monic_resultant_eq_product (f g : Polynomial ℂ) (hf : f.Monic) :
    resultant f g = (f.roots.map g.eval).prod := by
  simpa [hf.leadingCoeff] using resultant_eq_prod_eval f g g.natDegree le_rfl (IsAlgClosed.splits f)

theorem derivative_product_resultant (f g : Polynomial ℂ) (hf : f.Monic) (hg : g.Monic) :
    resultant (f * g) (f * g).derivative =
      resultant f f.derivative * resultant f g * resultant g f * resultant g g.derivative := by
  classical
  rw [monic_resultant_eq_product _ _ (hf.mul hg), roots_mul (mul_ne_zero hf.ne_zero hg.ne_zero),
      Multiset.map_add, Multiset.prod_add]
  have hLeft : (f.roots.map (f * g).derivative.eval).prod =
      (f.roots.map f.derivative.eval).prod * (f.roots.map g.eval).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    have hz0 : f.eval z = 0 := (mem_roots hf.ne_zero).mp hz
    simp [derivative_mul, hz0]
  have hRight : (g.roots.map (f * g).derivative.eval).prod =
      (g.roots.map f.eval).prod * (g.roots.map g.derivative.eval).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    have hz0 : g.eval z = 0 := (mem_roots hg.ne_zero).mp hz
    simp [derivative_mul, hz0]
  rw [hLeft, hRight, monic_resultant_eq_product _ _ hf, monic_resultant_eq_product _ _ hf,
      monic_resultant_eq_product _ _ hg, monic_resultant_eq_product _ _ hg]
  ring

theorem monic_resultant_derivative (f : Polynomial ℂ) (hf : f.Monic) :
    resultant f f.derivative = (-1 : ℂ) ^ f.natDegree.choose 2 * f.discr := by
  by_cases hZero : f.natDegree = 0
  · obtain rfl := hf.natDegree_eq_zero.mp hZero
    have hOne : (1 : Polynomial ℂ).discr = 1 := by simpa using discr_C (1 : ℂ)
    simp [hOne]
  · have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hZero))
    simpa [Nat.choose_two_right, hf.leadingCoeff] using h

theorem choose_two_add (n m : ℕ) :
    (n + m).choose 2 = n.choose 2 + m.choose 2 + n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    rw [ih, Nat.mul_succ]
    omega

/-- Exact product formula, including constant monic factors and repeated roots.
The squared resultant is the full moving/stationary collision contribution. -/
theorem monic_discriminant_mul (f g : Polynomial ℂ) (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * (resultant f g) ^ 2 := by
  have hN : (f * g).natDegree = f.natDegree + g.natDegree := natDegree_mul hf.ne_zero hg.ne_zero
  have hRes := derivative_product_resultant f g hf hg
  rw [monic_resultant_derivative _ (hf.mul hg), monic_resultant_derivative _ hf,
      monic_resultant_derivative _ hg, resultant_comm g f] at hRes
  have hSign : (-1 : ℂ) ^ (f.natDegree + g.natDegree).choose 2 =
      (-1 : ℂ) ^ f.natDegree.choose 2 * (-1 : ℂ) ^ g.natDegree.choose 2 *
        (-1 : ℂ) ^ (g.natDegree * f.natDegree) := by
    rw [choose_two_add, pow_add, pow_add, Nat.mul_comm f.natDegree]
  rw [hN, hSign] at hRes
  have hNonzero : (-1 : ℂ) ^ f.natDegree.choose 2 * (-1 : ℂ) ^ g.natDegree.choose 2 *
      (-1 : ℂ) ^ (g.natDegree * f.natDegree) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hNonzero
  calc
    _ = _ := hRes
    _ = _ := by ring

theorem reduced_pencil_monic (f v : Polynomial ℂ) (hf : f.Monic)
    (hDegree : v.natDegree < f.natDegree) (t : ℂ) : (f - C t * v).Monic := by
  exact hf.sub_of_left (degree_lt_degree ((natDegree_C_mul_le t v).trans_lt hDegree))

theorem stationary_moving_discriminant (h f v : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree) (t : ℂ) :
    (h * f - C t * (h * v)).discr =
      h.discr * (f - C t * v).discr * (resultant h (f - C t * v)) ^ 2 := by
  have hFactor : h * f - C t * (h * v) = h * (f - C t * v) := by ring
  rw [hFactor]
  exact monic_discriminant_mul h _ hh (reduced_pencil_monic f v hf hDegree t)

/-- Parameter polynomial recording every moving/stationary coincidence.
Roots of the stationary factor occur with their full multiplicities. -/
def stationaryResultantPolynomial (h f v : Polynomial ℂ) : Polynomial ℂ :=
  (h.roots.map (fun w => C (f.eval w) - X * C (v.eval w))).prod

theorem stationaryResultantPolynomial_eval (h f v : Polynomial ℂ) (hh : h.Monic) (t : ℂ) :
    (stationaryResultantPolynomial h f v).eval t = resultant h (f - C t * v) := by
  rw [monic_resultant_eq_product _ _ hh]
  simp only [stationaryResultantPolynomial, eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro w _
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X]

/-- An explicit evaluation identity for the moving discriminant is enough to
identify the full polynomial; no root enumeration or numerical oracle enters. -/
theorem full_discriminant_polynomial_factorization (h f v full moving : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree)
    (hFull : ∀ t : ℂ, full.eval t = (h * f - C t * (h * v)).discr)
    (hMoving : ∀ t : ℂ, moving.eval t = (f - C t * v).discr) :
    full = C h.discr * moving * (stationaryResultantPolynomial h f v) ^ 2 := by
  apply Polynomial.funext
  intro t
  rw [hFull t, stationary_moving_discriminant h f v hh hf hDegree t]
  simp only [eval_mul, eval_C, eval_pow, stationaryResultantPolynomial_eval h f v hh, hMoving]

theorem stationary_square_dvd_full (h f v full moving : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree)
    (hFull : ∀ t : ℂ, full.eval t = (h * f - C t * (h * v)).discr)
    (hMoving : ∀ t : ℂ, moving.eval t = (f - C t * v).discr) :
    (stationaryResultantPolynomial h f v) ^ 2 ∣ full := by
  rw [full_discriminant_polynomial_factorization h f v full moving hh hf hDegree hFull hMoving]
  exact dvd_mul_left _ _

theorem moving_discriminant_dvd_full (h f v full moving : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree)
    (hFull : ∀ t : ℂ, full.eval t = (h * f - C t * (h * v)).discr)
    (hMoving : ∀ t : ℂ, moving.eval t = (f - C t * v).discr) : moving ∣ full := by
  rw [full_discriminant_polynomial_factorization h f v full moving hh hf hDegree hFull hMoving]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Orders add even if several moving and stationary collisions have the same
parameter. The nonzero full polynomial is essential for finite multiplicities. -/
theorem full_discriminant_rootMultiplicity (h f v full moving : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree)
    (hFull : ∀ t : ℂ, full.eval t = (h * f - C t * (h * v)).discr)
    (hMoving : ∀ t : ℂ, moving.eval t = (f - C t * v).discr)
    (hFullNe : full ≠ 0) (t0 : ℂ) :
    full.rootMultiplicity t0 = moving.rootMultiplicity t0 +
      2 * (stationaryResultantPolynomial h f v).rootMultiplicity t0 := by
  have hFactor := full_discriminant_polynomial_factorization h f v full moving hh hf hDegree hFull hMoving
  have hProductNe : C h.discr * moving * (stationaryResultantPolynomial h f v) ^ 2 ≠ 0 := by
    rw [← hFactor]
    exact hFullNe
  have hFirstNe := left_ne_zero_of_mul hProductNe
  have hSquareNe := right_ne_zero_of_mul hProductNe
  have hStationaryNe : stationaryResultantPolynomial h f v ≠ 0 := by
    intro he
    simp [he] at hSquareNe
  rw [hFactor, rootMultiplicity_mul hProductNe, rootMultiplicity_mul hFirstNe, rootMultiplicity_C,
      pow_two, rootMultiplicity_mul (mul_ne_zero hStationaryNe hStationaryNe)]
  omega

theorem stationary_multiplicity_bound (h f v full moving : Polynomial ℂ)
    (hh : h.Monic) (hf : f.Monic) (hDegree : v.natDegree < f.natDegree)
    (hFull : ∀ t : ℂ, full.eval t = (h * f - C t * (h * v)).discr)
    (hMoving : ∀ t : ℂ, moving.eval t = (f - C t * v).discr)
    (hFullNe : full ≠ 0) (t0 : ℂ) :
    2 * (stationaryResultantPolynomial h f v).rootMultiplicity t0 ≤ full.rootMultiplicity t0 := by
  rw [full_discriminant_rootMultiplicity h f v full moving hh hf hDegree hFull hMoving hFullNe]
  omega

end NLADiscriminantProduct

end

/-! Constructed moving discriminant and exact additive critical-value multiplicity formula. -/

noncomputable section

namespace NLACriticalResultant

open Polynomial

def pencil (f q : Polynomial ℂ) (t : ℂ) : Polynomial ℂ := f - Polynomial.C t * q

def criticalPolynomial (f q : Polynomial ℂ) : Polynomial ℂ := f.derivative * q - f * q.derivative

theorem pencil_natDegree (f q : Polynomial ℂ) (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    (pencil f q t).natDegree = f.natDegree := by
  exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    ((Polynomial.natDegree_C_mul_le t q).trans_lt hdeg)

theorem pencil_monic (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) : (pencil f q t).Monic := by
  exact hf.sub_of_left (Polynomial.degree_lt_degree ((Polynomial.natDegree_C_mul_le t q).trans_lt hdeg))

theorem criticalPolynomial_pencil (f q : Polynomial ℂ) (t : ℂ) :
    criticalPolynomial (pencil f q t) q = criticalPolynomial f q := by
  simp only [criticalPolynomial, pencil, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add]
  ring

theorem criticalPolynomial_ne_zero (f q : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) : criticalPolynomial f q ≠ 0 := by
  have hN : 0 < f.natDegree := (Nat.zero_le q.natDegree).trans_lt hdeg
  have hdf : f.derivative ≠ 0 := by
    intro hz
    have hfC := Polynomial.eq_C_of_derivative_eq_zero hz
    have hzero : f.natDegree = 0 := by rw [hfC, Polynomial.natDegree_C]
    exact hN.ne' hzero
  intro hcrit
  have hmul : f.derivative * q = f * q.derivative := sub_eq_zero.mp hcrit
  have hdvd : f ∣ f.derivative := hcop.dvd_of_dvd_mul_right ⟨q.derivative, hmul⟩
  exact (not_le_of_gt (Polynomial.natDegree_derivative_lt hN.ne'))
    (Polynomial.natDegree_le_of_dvd hdvd hdf)

theorem denominator_ne_zero (f q : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) : q ≠ 0 := by
  intro hq
  have hc := criticalPolynomial_ne_zero f q hdeg hcop
  simp only [criticalPolynomial, hq, Polynomial.derivative_zero, mul_zero, sub_zero, ne_eq,
    not_true_eq_false] at hc

theorem resultant_nonzero_of_coprime (f q : Polynomial ℂ) (hcop : IsCoprime f q) :
    Polynomial.resultant f q ≠ 0 := Polynomial.resultant_ne_zero f q hcop

theorem eval_nonzero_of_denominator_zero (f q : Polynomial ℂ) (w : ℂ)
    (hcop : IsCoprime f q) (hq : q.eval w = 0) : f.eval w ≠ 0 := by
  intro hf
  obtain ⟨a, b, hab⟩ := hcop
  have heval := congrArg (Polynomial.eval w) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hf, hq,
    mul_zero, add_zero] at heval
  exact zero_ne_one heval

/-- A monic first polynomial removes all degree-padding leading-coefficient
factors, so the usual root product is valid at any adequate second degree. -/
theorem monic_resultant_eq_root_product (p r : Polynomial ℂ) (hp : p.Monic)
    (m : ℕ) (hm : r.natDegree ≤ m) :
    Polynomial.resultant p r p.natDegree m = (p.roots.map r.eval).prod := by
  rw [Polynomial.resultant_eq_prod_eval p r m hm (IsAlgClosed.splits p), hp.leadingCoeff,
    one_pow, one_mul]

theorem monic_resultant_degree_padding (p r : Polynomial ℂ) (hp : p.Monic)
    (m : ℕ) (hm : r.natDegree ≤ m) :
    Polynomial.resultant p r p.natDegree m = Polynomial.resultant p r := by
  rw [monic_resultant_eq_root_product p r hp m hm,
    monic_resultant_eq_root_product p r hp r.natDegree le_rfl]

/-- Critical evaluation at a fibre root is exactly p'(w)*q(w); the product
formula proves the resultant identity even when critical degrees drop. -/
theorem monic_resultant_critical (p q : Polynomial ℂ) (hp : p.Monic) :
    Polynomial.resultant p (criticalPolynomial p q) =
      Polynomial.resultant p p.derivative * Polynomial.resultant p q := by
  rw [monic_resultant_eq_root_product p _ hp _ le_rfl,
    monic_resultant_eq_root_product p p.derivative hp _ le_rfl,
    monic_resultant_eq_root_product p q hp _ le_rfl, ← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro w hw
  have hpw : p.eval w = 0 := (Polynomial.mem_roots hp.ne_zero).mp hw
  simp only [criticalPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, hpw, zero_mul, sub_zero]

theorem resultant_pencil_denominator (f q : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    Polynomial.resultant (pencil f q t) q = Polynomial.resultant f q := by
  rw [Polynomial.resultant_comm, Polynomial.resultant_comm f q,
    pencil_natDegree f q hdeg t,
    Polynomial.resultant_eq_prod_eval q (pencil f q t) f.natDegree
      (pencil_natDegree f q hdeg t).le (IsAlgClosed.splits q),
    Polynomial.resultant_eq_prod_eval q f f.natDegree le_rfl (IsAlgClosed.splits q)]
  congr 2
  congr 1
  apply Multiset.map_congr rfl
  intro w hw
  by_cases hq : q = 0
  · simp only [hq, Polynomial.roots_zero, Multiset.notMem_zero] at hw
  · have hqw : q.eval w = 0 := (Polynomial.mem_roots hq).mp hw
    simp only [pencil, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hqw, mul_zero, sub_zero]

theorem resultant_pencil_critical (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    Polynomial.resultant (pencil f q t) (criticalPolynomial f q) =
      Polynomial.resultant (pencil f q t) (pencil f q t).derivative * Polynomial.resultant f q := by
  rw [← criticalPolynomial_pencil f q t, monic_resultant_critical _ q (pencil_monic f q hf hdeg t),
    resultant_pencil_denominator f q hdeg t]

/-- Repetitions in R.roots are retained; different critical points can give
the same parameter and each contributes a separate linear factor. -/
def criticalValueFactor (f q : Polynomial ℂ) (w : ℂ) : Polynomial ℂ :=
  Polynomial.C (f.eval w) - Polynomial.X * Polynomial.C (q.eval w)

def criticalValuePolynomial (f q R : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (R.leadingCoeff ^ f.natDegree) * (R.roots.map (criticalValueFactor f q)).prod

theorem criticalValueFactor_eval (f q : Polynomial ℂ) (w t : ℂ) :
    (criticalValueFactor f q w).eval t = f.eval w - t * q.eval w := by
  simp only [criticalValueFactor, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem resultant_critical_first_root_product (f q R : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    Polynomial.resultant R (pencil f q t) =
      R.leadingCoeff ^ f.natDegree * (R.roots.map (fun w => f.eval w - t * q.eval w)).prod := by
  rw [Polynomial.resultant_eq_prod_eval R (pencil f q t) (pencil f q t).natDegree le_rfl
    (IsAlgClosed.splits R), pencil_natDegree f q hdeg t]
  simp only [pencil, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]

theorem criticalValuePolynomial_eval (f q R : Polynomial ℂ)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    (criticalValuePolynomial f q R).eval t = Polynomial.resultant R (pencil f q t) := by
  rw [resultant_critical_first_root_product f q R hdeg t]
  simp only [criticalValuePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_apply, criticalValueFactor_eval]

theorem criticalValueFactor_ne_zero (f q : Polynomial ℂ) (w : ℂ)
    (hcop : IsCoprime f q) : criticalValueFactor f q w ≠ 0 := by
  by_cases hq : q.eval w = 0
  · have hf := eval_nonzero_of_denominator_zero f q w hcop hq
    simpa only [criticalValueFactor, hq, Polynomial.C_0, mul_zero, sub_zero] using
      (Polynomial.C_ne_zero.mpr hf)
  · have hcoeff : (criticalValueFactor f q w).coeff 1 = -q.eval w := by
      simp [criticalValueFactor]
    intro hz
    rw [hz, Polynomial.coeff_zero] at hcoeff
    exact hq (neg_eq_zero.mp hcoeff.symm)

theorem criticalValuePolynomial_ne_zero (f q R : Polynomial ℂ)
    (hR : R ≠ 0) (hcop : IsCoprime f q) : criticalValuePolynomial f q R ≠ 0 := by
  apply mul_ne_zero
  · exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hR))
  · apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨w, hw, heq⟩ := Multiset.mem_map.mp hz
    exact criticalValueFactor_ne_zero f q w hcop heq

theorem resultant_pencil_derivative_discriminant (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    Polynomial.resultant (pencil f q t) (pencil f q t).derivative =
      (-1 : ℂ) ^ (f.natDegree * (f.natDegree - 1) / 2) * (pencil f q t).discr := by
  have hN : 0 < (pencil f q t).natDegree := by
    rw [pencil_natDegree f q hdeg t]
    exact (Nat.zero_le q.natDegree).trans_lt hdeg
  have hres := Polynomial.resultant_deriv (f := pencil f q t)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hN)
  rw [monic_resultant_degree_padding _ _ (pencil_monic f q hf hdeg t) _
    (Polynomial.natDegree_derivative_le _), (pencil_monic f q hf hdeg t).leadingCoeff,
    mul_one, pencil_natDegree f q hdeg t] at hres
  simpa only [pencil_natDegree f q hdeg t] using hres

def discriminantScalar (f q : Polynomial ℂ) : ℂ :=
  (-1 : ℂ) ^ ((criticalPolynomial f q).natDegree * f.natDegree +
    f.natDegree * (f.natDegree - 1) / 2) * Polynomial.resultant f q

theorem discriminantScalar_ne_zero (f q : Polynomial ℂ) (hcop : IsCoprime f q) :
    discriminantScalar f q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (resultant_nonzero_of_coprime f q hcop)

/-- Exact pointwise resultant/discriminant relation; the scalar is independent
of the parameter and nonzero for coprime f,q. -/
theorem criticalValuePolynomial_eval_discriminant (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (t : ℂ) :
    (criticalValuePolynomial f q (criticalPolynomial f q)).eval t =
      discriminantScalar f q * (pencil f q t).discr := by
  rw [criticalValuePolynomial_eval f q _ hdeg t, Polynomial.resultant_comm,
    resultant_pencil_critical f q hf hdeg t,
    resultant_pencil_derivative_discriminant f q hf hdeg t, pencil_natDegree f q hdeg t]
  unfold discriminantScalar
  rw [pow_add]
  ring

/-- g is an explicit polynomial with the stated evaluation identity, not a
discriminant oracle. The conclusion identifies its actual coefficients. -/
theorem criticalValuePolynomial_eq_scalar_mul (f q g : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (pencil f q t).discr) :
    criticalValuePolynomial f q (criticalPolynomial f q) = Polynomial.C (discriminantScalar f q) * g := by
  apply Polynomial.funext
  intro t
  rw [criticalValuePolynomial_eval_discriminant f q hf hdeg t, Polynomial.eval_mul,
    Polynomial.eval_C, hG t]

theorem criticalValueFactor_eq_linear (f q : Polynomial ℂ) (w : ℂ) (hq : q.eval w ≠ 0) :
    criticalValueFactor f q w = Polynomial.C (-q.eval w) *
      (Polynomial.X - Polynomial.C (f.eval w / q.eval w)) := by
  have hscalar : (-q.eval w) * (f.eval w / q.eval w) = -f.eval w := by
    field_simp
  symm
  rw [mul_sub, ← Polynomial.C_mul, hscalar]
  simp only [map_neg, criticalValueFactor]
  ring

theorem criticalValueFactor_rootMultiplicity (f q : Polynomial ℂ) (w t0 : ℂ) :
    (criticalValueFactor f q w).rootMultiplicity t0 =
      if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t0 then 1 else 0 := by
  classical
  by_cases hq : q.eval w = 0
  · simp only [criticalValueFactor, hq, Polynomial.C_0, mul_zero, sub_zero,
      Polynomial.rootMultiplicity_C, ne_eq, not_true_eq_false, false_and, ite_false]
  · rw [criticalValueFactor_eq_linear f q w hq, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hq)) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C]
    simp only [hq, ne_eq, not_false_eq_true, true_and, eq_comm]

/-- Multiplicity of a nonzero polynomial product is the full sum of factor
multiplicities, including repetitions in the indexing multiset. -/
theorem rootMultiplicity_multiset_product (points : Multiset ℂ) (factors : ℂ → Polynomial ℂ)
    (hne : ∀ w ∈ points, factors w ≠ 0) (t0 : ℂ) :
    (points.map factors).prod.rootMultiplicity t0 =
      (points.map (fun w => (factors w).rootMultiplicity t0)).sum := by
  induction points using Multiset.induction_on with
  | empty => simp
  | cons w points ih =>
      have htail : ∀ z ∈ points, factors z ≠ 0 := fun z hz => hne z (Multiset.mem_cons_of_mem hz)
      have hprod : (points.map factors).prod ≠ 0 := by
        apply Multiset.prod_ne_zero
        intro hz
        obtain ⟨z, hz, heq⟩ := Multiset.mem_map.mp hz
        exact htail z hz heq
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (hne w (Multiset.mem_cons_self _ _)) hprod), ih htail]

/-- Exact critical-value multiplicity, with all critical points at the same
value added and with poles contributing only nonzero constant factors. -/
theorem criticalValuePolynomial_rootMultiplicity (f q R : Polynomial ℂ) (hR : R ≠ 0)
    (hcop : IsCoprime f q) (t0 : ℂ) :
    (criticalValuePolynomial f q R).rootMultiplicity t0 =
      ∑ w ∈ R.roots.toFinset,
        if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t0 then R.rootMultiplicity w else 0 := by
  classical
  have hconst : Polynomial.C (R.leadingCoeff ^ f.natDegree) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hR))
  have hprod : (R.roots.map (criticalValueFactor f q)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨w, hw, heq⟩ := Multiset.mem_map.mp hz
    exact criticalValueFactor_ne_zero f q w hcop heq
  rw [criticalValuePolynomial, Polynomial.rootMultiplicity_mul (mul_ne_zero hconst hprod),
    Polynomial.rootMultiplicity_C, zero_add, rootMultiplicity_multiset_product _ _
      (fun w hw => criticalValueFactor_ne_zero f q w hcop) t0]
  simp_rw [criticalValueFactor_rootMultiplicity]
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul, Polynomial.count_roots, mul_ite, mul_one, mul_zero]
  simp

theorem discriminant_polynomial_ne_zero (f q g : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q)
    (hG : ∀ t : ℂ, g.eval t = (pencil f q t).discr) : g ≠ 0 := by
  have hCV := criticalValuePolynomial_ne_zero f q (criticalPolynomial f q)
    (criticalPolynomial_ne_zero f q hdeg hcop) hcop
  have hid := criticalValuePolynomial_eq_scalar_mul f q g hf hdeg hG
  intro hg
  rw [hid, hg, mul_zero] at hCV
  exact hCV rfl

/-- The complete parameter-discriminant multiplicity formula. g is any actual
polynomial with the supplied evaluation identity; no zero-count or multiplicity
formula is assumed about it. -/
theorem discriminant_rootMultiplicity_eq_critical_sum (f q g : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q)
    (hG : ∀ t : ℂ, g.eval t = (pencil f q t).discr) (t0 : ℂ) :
    g.rootMultiplicity t0 =
      ∑ w ∈ (criticalPolynomial f q).roots.toFinset,
        if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t0
        then (criticalPolynomial f q).rootMultiplicity w else 0 := by
  have hg := discriminant_polynomial_ne_zero f q g hf hdeg hcop hG
  have hid := criticalValuePolynomial_eq_scalar_mul f q g hf hdeg hG
  have hroot : (criticalValuePolynomial f q (criticalPolynomial f q)).rootMultiplicity t0 =
      g.rootMultiplicity t0 := by
    rw [hid, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (discriminantScalar_ne_zero f q hcop)) hg),
      Polynomial.rootMultiplicity_C, zero_add]
  exact hroot.symm.trans (criticalValuePolynomial_rootMultiplicity f q _
    (criticalPolynomial_ne_zero f q hdeg hcop) hcop t0)

/-- Distinct critical points at one parameter contribute additively. This
finite-subset version can be combined with independently proved local e-1
orders and monodromy bounds without any Puiseux-root selection. -/
theorem finite_critical_contributions_le_discriminant (f q g : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q)
    (hG : ∀ t : ℂ, g.eval t = (pencil f q t).discr) (t0 : ℂ) (points : Finset ℂ)
    (hcritical : ∀ w ∈ points, (criticalPolynomial f q).IsRoot w)
    (hq : ∀ w ∈ points, q.eval w ≠ 0)
    (hvalue : ∀ w ∈ points, f.eval w / q.eval w = t0) :
    (∑ w ∈ points, (criticalPolynomial f q).rootMultiplicity w) ≤ g.rootMultiplicity t0 := by
  classical
  rw [discriminant_rootMultiplicity_eq_critical_sum f q g hf hdeg hcop hG t0]
  have hsubset : points ⊆ (criticalPolynomial f q).roots.toFinset := by
    intro w hw
    simpa only [Multiset.mem_toFinset] using
      (Polynomial.mem_roots (criticalPolynomial_ne_zero f q hdeg hcop)).mpr (hcritical w hw)
  calc
    (∑ w ∈ points, (criticalPolynomial f q).rootMultiplicity w) =
        ∑ w ∈ points, if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t0
          then (criticalPolynomial f q).rootMultiplicity w else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact (ite_eq_left ⟨hq w hw, hvalue w hw⟩).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun w hw hn => Nat.zero_le _)

/-- An actual parameter-discriminant polynomial for the reduced coprime moving
pencil, constructed from the critical-value resultant with its nonzero scalar. -/
def movingDiscriminantPolynomial (f q : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C ((discriminantScalar f q)⁻¹) *
    criticalValuePolynomial f q (criticalPolynomial f q)

theorem movingDiscriminantPolynomial_eval (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) (t : ℂ) :
    (movingDiscriminantPolynomial f q).eval t = (pencil f q t).discr := by
  rw [movingDiscriminantPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    criticalValuePolynomial_eval_discriminant f q hf hdeg t, ← mul_assoc,
    inv_mul_cancel₀ (discriminantScalar_ne_zero f q hcop), one_mul]

/-- The exact sum is now available for a constructed polynomial, without any
external polynomial-existence or evaluation witness. -/
theorem movingDiscriminantPolynomial_rootMultiplicity (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) (t0 : ℂ) :
    (movingDiscriminantPolynomial f q).rootMultiplicity t0 =
      ∑ w ∈ (criticalPolynomial f q).roots.toFinset,
        if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t0
        then (criticalPolynomial f q).rootMultiplicity w else 0 := by
  exact discriminant_rootMultiplicity_eq_critical_sum f q _ hf hdeg hcop
    (movingDiscriminantPolynomial_eval f q hf hdeg hcop) t0

end NLACriticalResultant

end

/-! Actual monic gcd reduction, simple factors and regular zero of the reduced quotient. -/

noncomputable section

namespace NLAGcdPencilReduction

open Polynomial

/-- The actual normalized polynomial gcd; over ℂ its nonzero value is monic. -/
def stationaryFactor (p q : Polynomial ℂ) : Polynomial ℂ := gcd p q

def movingNumerator (p q : Polynomial ℂ) : Polynomial ℂ := p / stationaryFactor p q

def movingDenominator (p q : Polynomial ℂ) : Polynomial ℂ := q / stationaryFactor p q

theorem stationaryFactor_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0) :
    stationaryFactor p q ≠ 0 := gcd_ne_zero_of_left hp

theorem stationaryFactor_dvd_left (p q : Polynomial ℂ) : stationaryFactor p q ∣ p :=
  gcd_dvd_left p q

theorem stationaryFactor_dvd_right (p q : Polynomial ℂ) : stationaryFactor p q ∣ q :=
  gcd_dvd_right p q

theorem stationaryFactor_monic (p q : Polynomial ℂ) (hp : p ≠ 0) :
    (stationaryFactor p q).Monic := by
  classical
  simpa only [stationaryFactor, normalize_gcd] using
    (Polynomial.monic_normalize (stationaryFactor_ne_zero p q hp))

theorem stationary_mul_movingNumerator (p q : Polynomial ℂ) (hp : p ≠ 0) :
    stationaryFactor p q * movingNumerator p q = p :=
  EuclideanDomain.mul_div_cancel' (stationaryFactor_ne_zero p q hp)
    (stationaryFactor_dvd_left p q)

theorem stationary_mul_movingDenominator (p q : Polynomial ℂ) (hp : p ≠ 0) :
    stationaryFactor p q * movingDenominator p q = q :=
  EuclideanDomain.mul_div_cancel' (stationaryFactor_ne_zero p q hp)
    (stationaryFactor_dvd_right p q)

theorem movingNumerator_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0) :
    movingNumerator p q ≠ 0 := left_div_gcd_ne_zero hp

theorem movingDenominator_ne_zero (p q : Polynomial ℂ) (hq : q ≠ 0) :
    movingDenominator p q ≠ 0 := right_div_gcd_ne_zero hq

theorem movingNumerator_monic (p q : Polynomial ℂ) (hp : p.Monic) :
    (movingNumerator p q).Monic := by
  apply (stationaryFactor_monic p q hp.ne_zero).of_mul_monic_left
  rw [stationary_mul_movingNumerator p q hp.ne_zero]
  exact hp

theorem movingNumerator_dvd (p q : Polynomial ℂ) (hp : p ≠ 0) :
    movingNumerator p q ∣ p := by
  exact ⟨stationaryFactor p q, by rw [mul_comm, stationary_mul_movingNumerator p q hp]⟩

theorem movingDenominator_dvd (p q : Polynomial ℂ) (hp : p ≠ 0) :
    movingDenominator p q ∣ q := by
  exact ⟨stationaryFactor p q, by rw [mul_comm, stationary_mul_movingDenominator p q hp]⟩

theorem reduced_pair_coprime (p q : Polynomial ℂ) (hq : q ≠ 0) :
    IsCoprime (movingNumerator p q) (movingDenominator p q) :=
  isCoprime_div_gcd_div_gcd hq

theorem stationaryFactor_separable (p q : Polynomial ℂ) (hp : p.Separable) :
    (stationaryFactor p q).Separable := hp.of_dvd (stationaryFactor_dvd_left p q)

theorem movingNumerator_separable (p q : Polynomial ℂ) (hp : p ≠ 0) (hsep : p.Separable) :
    (movingNumerator p q).Separable := hsep.of_dvd (movingNumerator_dvd p q hp)

theorem stationary_moving_coprime (p q : Polynomial ℂ) (hp : p ≠ 0) (hsep : p.Separable) :
    IsCoprime (stationaryFactor p q) (movingNumerator p q) := by
  apply Polynomial.Separable.isCoprime
  rw [stationary_mul_movingNumerator p q hp]
  exact hsep

theorem reduced_natDegree_lt (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) :
    (movingDenominator p q).natDegree < (movingNumerator p q).natDegree := by
  apply Nat.lt_of_add_lt_add_left (n := (stationaryFactor p q).natDegree)
  rw [← Polynomial.natDegree_mul (stationaryFactor_ne_zero p q hp) (movingDenominator_ne_zero p q hq),
    ← Polynomial.natDegree_mul (stationaryFactor_ne_zero p q hp) (movingNumerator_ne_zero p q hp),
    stationary_mul_movingDenominator p q hp, stationary_mul_movingNumerator p q hp]
  exact hdeg

theorem reduced_degree_lt (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) :
    (movingDenominator p q).degree < (movingNumerator p q).degree :=
  Polynomial.degree_lt_degree (reduced_natDegree_lt p q hp hq hdeg)

theorem movingNumerator_natDegree_pos (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) : 0 < (movingNumerator p q).natDegree :=
  lt_of_le_of_lt (Nat.zero_le _) (reduced_natDegree_lt p q hp hq hdeg)

/-- Factorization of every actual pencil parameter, not just its value at zero. -/
theorem pencil_factorization (p q : Polynomial ℂ) (hp : p ≠ 0) (t : ℂ) :
    p - Polynomial.C t * q = stationaryFactor p q *
      (movingNumerator p q - Polynomial.C t * movingDenominator p q) := by
  calc
    p - Polynomial.C t * q = stationaryFactor p q * movingNumerator p q -
        Polynomial.C t * (stationaryFactor p q * movingDenominator p q) := by
      rw [stationary_mul_movingNumerator p q hp, stationary_mul_movingDenominator p q hp]
    _ = _ := by ring

theorem coprime_eval_right_ne_zero (f q : Polynomial ℂ) (hcop : IsCoprime f q)
    (w : ℂ) (hf : f.eval w = 0) : q.eval w ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hcop
  intro hq
  have heval := congrArg (fun r : Polynomial ℂ => r.eval w) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hf, hq,
    mul_zero, zero_add] at heval
  exact zero_ne_one heval

theorem moving_root_denominator_ne_zero (p q : Polynomial ℂ) (hq : q ≠ 0)
    (w : ℂ) (hw : (movingNumerator p q).eval w = 0) :
    (movingDenominator p q).eval w ≠ 0 :=
  coprime_eval_right_ne_zero _ _ (reduced_pair_coprime p q hq) w hw

theorem moving_root_derivative_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0)
    (hsep : p.Separable) (w : ℂ) (hw : (movingNumerator p q).eval w = 0) :
    (movingNumerator p q).derivative.eval w ≠ 0 :=
  coprime_eval_right_ne_zero _ _ (movingNumerator_separable p q hp hsep) w hw

theorem moving_root_stationary_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0)
    (hsep : p.Separable) (w : ℂ) (hw : (movingNumerator p q).eval w = 0) :
    (stationaryFactor p q).eval w ≠ 0 :=
  coprime_eval_right_ne_zero _ _ (stationary_moving_coprime p q hp hsep).symm w hw

theorem stationary_root_is_common (p q : Polynomial ℂ) (hp : p ≠ 0)
    (w : ℂ) (hw : (stationaryFactor p q).eval w = 0) : p.eval w = 0 ∧ q.eval w = 0 := by
  constructor
  · rw [← stationary_mul_movingNumerator p q hp, Polynomial.eval_mul, hw, zero_mul]
  · rw [← stationary_mul_movingDenominator p q hp, Polynomial.eval_mul, hw, zero_mul]

theorem moving_root_is_original_root (p q : Polynomial ℂ) (hp : p ≠ 0)
    (w : ℂ) (hw : (movingNumerator p q).eval w = 0) : p.eval w = 0 := by
  rw [← stationary_mul_movingNumerator p q hp, Polynomial.eval_mul, hw, mul_zero]

/-- Zero is a regular value of the actual reduced rational map: its derivative
at each numerator root is explicitly nonzero. No covering is assumed. -/
theorem reduced_zero_hasDerivAt (p q : Polynomial ℂ) (hq : q ≠ 0)
    (w : ℂ) (hw : (movingNumerator p q).eval w = 0) :
    HasDerivAt (fun z => (movingNumerator p q).eval z / (movingDenominator p q).eval z)
      ((movingNumerator p q).derivative.eval w / (movingDenominator p q).eval w) w := by
  have hv := moving_root_denominator_ne_zero p q hq w hw
  convert ((movingNumerator p q).hasDerivAt w).div
    ((movingDenominator p q).hasDerivAt w) hv using 1
  simp only [hw, zero_mul, sub_zero, pow_two]
  field_simp [hv]

theorem common_root_stationary (p q : Polynomial ℂ) (w : ℂ)
    (hp : p.eval w = 0) (hq : q.eval w = 0) : (stationaryFactor p q).eval w = 0 := by
  apply Polynomial.dvd_iff_isRoot.mp
  exact dvd_gcd (Polynomial.dvd_iff_isRoot.mpr hp) (Polynomial.dvd_iff_isRoot.mpr hq)

theorem original_root_partition (p q : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ) :
    p.eval w = 0 ↔ (stationaryFactor p q).eval w = 0 ∨ (movingNumerator p q).eval w = 0 := by
  have heval := congrArg (fun r : Polynomial ℂ => r.eval w)
    (stationary_mul_movingNumerator p q hp)
  rw [Polynomial.eval_mul] at heval
  rw [← heval, mul_eq_zero]

theorem stationary_root_pencil (p q : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ)
    (hw : (stationaryFactor p q).eval w = 0) (t : ℂ) :
    (p - Polynomial.C t * q).eval w = 0 := by
  obtain ⟨hpw, hqw⟩ := stationary_root_is_common p q hp w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hpw, hqw,
    mul_zero, sub_zero]

theorem reduced_zero_deriv_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hsep : p.Separable) (w : ℂ) (hw : (movingNumerator p q).eval w = 0) :
    deriv (fun z => (movingNumerator p q).eval z / (movingDenominator p q).eval z) w ≠ 0 := by
  rw [(reduced_zero_hasDerivAt p q hq w hw).deriv]
  exact div_ne_zero (moving_root_derivative_ne_zero p q hp hsep w hw)
    (moving_root_denominator_ne_zero p q hq w hw)

/-- A single source-facing bundle, with all reduced data defined by the gcd. -/
theorem source_reduction (p q : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable)
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) :
    (stationaryFactor p q).Monic ∧ (movingNumerator p q).Monic ∧
    (stationaryFactor p q).Separable ∧ (movingNumerator p q).Separable ∧
    IsCoprime (stationaryFactor p q) (movingNumerator p q) ∧
    IsCoprime (movingNumerator p q) (movingDenominator p q) ∧
    movingDenominator p q ≠ 0 ∧
    (movingDenominator p q).natDegree < (movingNumerator p q).natDegree ∧
    (∀ t : ℂ, p - Polynomial.C t * q = stationaryFactor p q *
      (movingNumerator p q - Polynomial.C t * movingDenominator p q)) ∧
    (∀ w : ℂ, (movingNumerator p q).eval w = 0 →
      (movingDenominator p q).eval w ≠ 0 ∧
      deriv (fun z => (movingNumerator p q).eval z / (movingDenominator p q).eval z) w ≠ 0) := by
  exact ⟨stationaryFactor_monic p q hp.ne_zero, movingNumerator_monic p q hp,
    stationaryFactor_separable p q hsep, movingNumerator_separable p q hp.ne_zero hsep,
    stationary_moving_coprime p q hp.ne_zero hsep, reduced_pair_coprime p q hq,
    movingDenominator_ne_zero p q hq, reduced_natDegree_lt p q hp.ne_zero hq hdeg,
    pencil_factorization p q hp.ne_zero, fun w hw =>
      ⟨moving_root_denominator_ne_zero p q hq w hw,
        reduced_zero_deriv_ne_zero p q hp.ne_zero hq hsep w hw⟩⟩

end NLAGcdPencilReduction

end

/-! Actual regular-value rational covering, surjectivity and exact regular-fiber degree. -/

noncomputable section

namespace NLARationalCover

open Polynomial Set Filter Topology
open NLAProperRationalMap

def criticalPolynomial (p q : Polynomial ℂ) : Polynomial ℂ := p.derivative * q - p * q.derivative
def rationalValue (p q : Polynomial ℂ) (z : ℂ) : ℂ := p.eval z / q.eval z
def criticalPoints (p q : Polynomial ℂ) : Set ℂ :=
  (criticalPolynomial p q).rootSet ℂ ∩ {z | q.eval z ≠ 0}
def criticalValues (p q : Polynomial ℂ) : Set ℂ := rationalValue p q '' criticalPoints p q
def regularValues (p q : Polynomial ℂ) : Set ℂ := (criticalValues p q)ᶜ
def fiberPolynomial (p q : Polynomial ℂ) (t : ℂ) : Polynomial ℂ := p - C t * q

theorem degree_positive_of_gap (p q : Polynomial ℂ) (hq : q ≠ 0) (hdeg : q.degree < p.degree) :
    (0 : WithBot ℕ) < p.degree := by
  have hqdeg : (0 : WithBot ℕ) ≤ q.degree := by
    rw [Polynomial.degree_eq_natDegree hq]
    exact_mod_cast Nat.zero_le q.natDegree
  exact hqdeg.trans_lt hdeg

theorem criticalPolynomial_ne_zero (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) : criticalPolynomial p q ≠ 0 := by
  intro hz
  have heq : p.derivative * q = p * q.derivative := sub_eq_zero.mp hz
  have hdiv : p ∣ p.derivative * q := by rw [heq]; exact dvd_mul_right _ _
  have hderiv : p.derivative = 0 := Polynomial.dvd_derivative_iff.mp (hcop.dvd_of_dvd_mul_right hdiv)
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have hpdeg := degree_positive_of_gap p q hq hdeg
  rw [hconst] at hpdeg
  exact (not_lt_of_ge Polynomial.degree_C_le) hpdeg

theorem criticalPoints_finite (p q : Polynomial ℂ) : (criticalPoints p q).Finite :=
  ((criticalPolynomial p q).rootSet_finite ℂ).subset (fun _ hx => hx.1)

theorem criticalValues_finite (p q : Polynomial ℂ) : (criticalValues p q).Finite :=
  (criticalPoints_finite p q).image _

theorem regularValues_open (p q : Polynomial ℂ) : IsOpen (regularValues p q) :=
  (criticalValues_finite p q).isClosed.isOpen_compl

theorem critical_eval_ne_zero_of_regular (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (z : ℂ)
    (hqz : q.eval z ≠ 0) (hregular : rationalValue p q z ∈ regularValues p q) :
    (criticalPolynomial p q).eval z ≠ 0 := by
  intro hzero
  apply hregular
  refine ⟨z, ⟨?_, hqz⟩, rfl⟩
  apply (Polynomial.mem_rootSet_of_ne (criticalPolynomial_ne_zero p q hq hdeg hcop)).mpr
  simpa only [Polynomial.coe_aeval_eq_eval] using hzero

theorem rationalValue_hasStrictDerivAt (p q : Polynomial ℂ) (z : ℂ) (hqz : q.eval z ≠ 0) :
    HasStrictDerivAt (rationalValue p q)
      ((criticalPolynomial p q).eval z / (q.eval z) ^ 2) z := by
  simpa [rationalValue, criticalPolynomial] using! (p.hasStrictDerivAt z).fun_div (q.hasStrictDerivAt z) hqz

theorem rationalValue_localHomeomorphOn (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsLocalHomeomorphOn (rationalValue p q)
      {z | q.eval z ≠ 0 ∧ rationalValue p q z ∈ regularValues p q} := by
  intro z hz
  have hderiv := rationalValue_hasStrictDerivAt p q z hz.1
  have hne : (criticalPolynomial p q).eval z / (q.eval z) ^ 2 ≠ 0 :=
    div_ne_zero (critical_eval_ne_zero_of_regular p q hq hdeg hcop z hz.1 hz.2) (pow_ne_zero _ hz.1)
  exact ⟨_, (hderiv.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source, by simp⟩

theorem rationalMap_localHomeomorphOn (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsLocalHomeomorphOn (rationalMap p q) (rationalMap p q ⁻¹' regularValues p q) := by
  have hIncl := (poleFreeDomain_open q).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have h := (rationalValue_localHomeomorphOn p q hq hdeg hcop).comp
    (hIncl.isLocalHomeomorphOn (s := rationalMap p q ⁻¹' regularValues p q))
    (fun z hz => ⟨z.property, hz⟩)
  exact h

theorem fiberPolynomial_degree (p q : Polynomial ℂ) (hdeg : q.degree < p.degree) (t : ℂ) :
    (fiberPolynomial p q t).degree = p.degree := by
  have hsmall : (C t * q).degree < p.degree := by
    apply lt_of_le_of_lt ?_ hdeg
    calc
      (C t * q).degree ≤ (C t).degree + q.degree := Polynomial.degree_mul_le (C t) q
      _ ≤ 0 + q.degree := add_le_add (Polynomial.degree_C_le (a := t)) (le_refl q.degree)
      _ = q.degree := zero_add _
  exact Polynomial.degree_sub_eq_left_of_degree_lt hsmall

theorem fiberPolynomial_ne_zero (p q : Polynomial ℂ) (hdeg : q.degree < p.degree) (t : ℂ) :
    fiberPolynomial p q t ≠ 0 := by
  apply Polynomial.ne_zero_of_degree_gt (show q.degree < (fiberPolynomial p q t).degree from ?_)
  rw [fiberPolynomial_degree p q hdeg t]
  exact hdeg

theorem rationalMap_eq_iff_fiber_root (p q : Polynomial ℂ) (t : ℂ) (z : PoleFreeDomain q) :
    rationalMap p q z = t ↔ (fiberPolynomial p q t).IsRoot z.val := by
  simp only [rationalMap, Polynomial.IsRoot, fiberPolynomial, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
  exact div_eq_iff z.property

theorem rationalMap_finite_fibers (p q : Polynomial ℂ) (hdeg : q.degree < p.degree) (t : ℂ) :
    (rationalMap p q ⁻¹' {t}).Finite := by
  have hfin := Polynomial.finite_setOfPred_isRoot (fiberPolynomial_ne_zero p q hdeg t)
  have hpull := Set.Finite.preimage (f := (Subtype.val : PoleFreeDomain q → ℂ))
    Subtype.coe_injective.injOn hfin
  exact hpull.subset (fun z hz => (rationalMap_eq_iff_fiber_root p q t z).mp hz)

theorem rationalMap_coveringOn_regularValues (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsCoveringMapOn (rationalMap p q) (regularValues p q) :=
  (rationalMap_isProperMap p q hq hdeg hcop).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun t _ => rationalMap_finite_fibers p q hdeg t)
    (rationalMap_localHomeomorphOn p q hq hdeg hcop)

theorem rationalMap_isCoveringMap_regular (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsCoveringMap ((regularValues p q).restrictPreimage (rationalMap p q)) :=
  (rationalMap_coveringOn_regularValues p q hq hdeg hcop).isCoveringMap_restrictPreimage

theorem fiber_root_no_pole (p q : Polynomial ℂ) (hcop : IsCoprime p q) (t z : ℂ)
    (hz : (fiberPolynomial p q t).IsRoot z) : q.eval z ≠ 0 := by
  intro hqz
  have hpz : p.eval z = 0 := by simpa [Polynomial.IsRoot, fiberPolynomial, hqz] using hz
  exact (coprime_no_common_eval_zero p q hcop z).elim (fun h => h hpz) (fun h => h hqz)

theorem rationalMap_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) : Function.Surjective (rationalMap p q) := by
  intro t
  have hpos : (0 : WithBot ℕ) < (fiberPolynomial p q t).degree := by
    rw [fiberPolynomial_degree p q hdeg t]
    exact degree_positive_of_gap p q hq hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (fiberPolynomial p q t) hpos.ne'
  let w : PoleFreeDomain q := ⟨z, fiber_root_no_pole p q hcop t z hz⟩
  exact ⟨w, (rationalMap_eq_iff_fiber_root p q t w).mpr hz⟩

theorem zero_regular_of_separable (p q : Polynomial ℂ) (hsep : p.Separable) :
    (0 : ℂ) ∈ regularValues p q := by
  rintro ⟨z, ⟨hcrit, hqz⟩, hvalue⟩
  have hpz : p.eval z = 0 := by
    change p.eval z / q.eval z = 0 at hvalue
    exact (div_eq_zero_iff.mp hvalue).resolve_right hqz
  have hp'z : p.derivative.eval z ≠ 0 :=
    (coprime_no_common_eval_zero p p.derivative ((Polynomial.separable_def p).mp hsep) z).resolve_left
      (by simp [hpz])
  have hzero : (criticalPolynomial p q).eval z = 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using Polynomial.aeval_eq_zero_of_mem_rootSet hcrit
  have hne : (criticalPolynomial p q).eval z ≠ 0 := by
    simpa [criticalPolynomial, hpz] using mul_ne_zero hp'z hqz
  exact hne hzero

theorem rationalMap_regular_isProperMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsProperMap ((regularValues p q).restrictPreimage (rationalMap p q)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨(rationalMap_continuous p q).restrictPreimage,
      (rationalMap_isProperMap p q hq hdeg hcop).isClosedMap.restrictPreimage (regularValues p q), ?_⟩
  intro t
  let S := rationalMap p q ⁻¹' regularValues p q
  have hfin := Set.Finite.preimage (f := (Subtype.val : S → PoleFreeDomain q))
    Subtype.coe_injective.injOn (rationalMap_finite_fibers p q hdeg t.val)
  apply Set.Finite.isCompact
  apply hfin.subset
  intro z hz
  change rationalMap p q z.val = t.val
  have he : (regularValues p q).restrictPreimage (rationalMap p q) z = t := hz
  exact congrArg Subtype.val he

theorem rationalMap_regular_isLocalHomeomorph (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsLocalHomeomorph ((regularValues p q).restrictPreimage (rationalMap p q)) :=
  (rationalMap_isCoveringMap_regular p q hq hdeg hcop).isLocalHomeomorph

theorem rationalMap_regular_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    Function.Surjective ((regularValues p q).restrictPreimage (rationalMap p q)) := by
  intro t
  obtain ⟨z, hz⟩ := rationalMap_surjective p q hq hdeg hcop t.val
  refine ⟨⟨z, ?_⟩, ?_⟩
  · change rationalMap p q z ∈ regularValues p q
    rw [hz]
    exact t.property
  · exact Subtype.ext hz

theorem fiberPolynomial_separable_of_regular (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (t : ℂ)
    (ht : t ∈ regularValues p q) : (fiberPolynomial p q t).Separable := by
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (k := ℂ) (K := ℂ) (fiberPolynomial p q t) (fiberPolynomial p q t).derivative).mpr
  intro z
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hroot : (fiberPolynomial p q t).eval z = 0
  · right
    intro hderiv
    have hqz : q.eval z ≠ 0 := fiber_root_no_pole p q hcop t z hroot
    have hpz : p.eval z = t * q.eval z := by
      simpa only [fiberPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        sub_eq_zero] using hroot
    have hp'z : p.derivative.eval z = t * q.derivative.eval z := by
      simpa only [fiberPolynomial, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] using hderiv
    have hvalue : rationalValue p q z = t := (div_eq_iff hqz).mpr hpz
    have hne := critical_eval_ne_zero_of_regular p q hq hdeg hcop z hqz (hvalue.symm ▸ ht)
    apply hne
    simp only [criticalPolynomial, Polynomial.eval_sub, Polynomial.eval_mul, hpz, hp'z]
    ring
  · exact Or.inl hroot

def fiberRootEquiv (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (hcop : IsCoprime p q) (t : ℂ) :
    {z : PoleFreeDomain q // rationalMap p q z = t} ≃ (fiberPolynomial p q t).rootSet ℂ where
  toFun z := ⟨z.val.val,
    (Polynomial.mem_rootSet_of_ne (fiberPolynomial_ne_zero p q hdeg t)).mpr
      (by simpa only [Polynomial.coe_aeval_eq_eval, Polynomial.IsRoot] using
        (rationalMap_eq_iff_fiber_root p q t z.val).mp z.property)⟩
  invFun z :=
    let hroot : (fiberPolynomial p q t).IsRoot z.val := by
      simpa only [Polynomial.coe_aeval_eq_eval, Polynomial.IsRoot] using
        Polynomial.aeval_eq_zero_of_mem_rootSet z.property
    let w : PoleFreeDomain q := ⟨z.val, fiber_root_no_pole p q hcop t z.val hroot⟩
    ⟨w, (rationalMap_eq_iff_fiber_root p q t w).mpr hroot⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl

theorem rationalMap_regular_fiber_card (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (t : ℂ)
    (ht : t ∈ regularValues p q) :
    Nat.card {z : PoleFreeDomain q // rationalMap p q z = t} = p.natDegree := by
  classical
  calc
    _ = Nat.card ((fiberPolynomial p q t).rootSet ℂ) := Nat.card_congr (fiberRootEquiv p q hdeg hcop t)
    _ = (fiberPolynomial p q t).natDegree := by
      rw [Nat.card_eq_fintype_card]
      exact Polynomial.card_rootSet_eq_natDegree
        (fiberPolynomial_separable_of_regular p q hq hdeg hcop t ht) (IsAlgClosed.splits_domain _)
    _ = p.natDegree := Polynomial.natDegree_eq_of_degree_eq (fiberPolynomial_degree p q hdeg t)

#print axioms degree_positive_of_gap
#print axioms criticalPolynomial_ne_zero
#print axioms criticalPoints_finite
#print axioms criticalValues_finite
#print axioms regularValues_open
#print axioms critical_eval_ne_zero_of_regular
#print axioms rationalValue_hasStrictDerivAt
#print axioms rationalValue_localHomeomorphOn
#print axioms rationalMap_localHomeomorphOn
#print axioms fiberPolynomial_degree
#print axioms fiberPolynomial_ne_zero
#print axioms rationalMap_eq_iff_fiber_root
#print axioms rationalMap_finite_fibers
#print axioms rationalMap_coveringOn_regularValues
#print axioms rationalMap_isCoveringMap_regular
#print axioms fiber_root_no_pole
#print axioms rationalMap_surjective
#print axioms zero_regular_of_separable
#print axioms rationalMap_regular_isProperMap
#print axioms rationalMap_regular_isLocalHomeomorph
#print axioms rationalMap_regular_surjective
#print axioms fiberPolynomial_separable_of_regular
#print axioms rationalMap_regular_fiber_card

end NLARationalCover

end

/-! Exact Euclidean characteristic-discriminant magnitude bounds without diagonalizability. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators Matrix.Norms.L2Operator

/-- Count the full n(n-1) ordered root differences, without dropping repeated
roots or requiring diagonalizability. -/
theorem rootDifferenceDiscriminant_norm_bound {n : ℕ} (eigenvals : Fin n → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hDifference : ∀ i j, i ≠ j → ‖eigenvals i - eigenvals j‖ ≤ L) :
    ‖rootDifferenceDiscriminant eigenvals‖ ≤ L ^ (n * (n - 1)) := by
  classical
  have hNorm := congrArg norm (off_diagonal_root_product eigenvals)
  simp only [norm_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hNorm
  have hRow (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, ‖eigenvals i - eigenvals j‖) ≤ L ^ (n - 1) := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, L := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact norm_nonneg _
        · intro j hj
          exact hDifference i j (Finset.ne_of_mem_erase hj).symm
      _ = _ := by simp
  calc
    ‖rootDifferenceDiscriminant eigenvals‖ = _ := hNorm.symm
    _ ≤ ∏ _i : Fin n, L ^ (n - 1) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.prod_nonneg (fun j _ => norm_nonneg _)
      · intro i _
        exact hRow i
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

theorem charpoly_discriminant_norm_bound {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (C : ℝ) (hB : ‖B‖ ≤ C) : ‖B.charpoly.discr‖ ≤ (2 * C) ^ (n * (n - 1)) := by
  classical
  obtain ⟨eigenvals, hFactor⟩ := exists_charpoly_root_factorization B
  have hRoot (i : Fin n) : B.charpoly.IsRoot (eigenvals i) := by
    rw [Polynomial.IsRoot, hFactor, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  rw [charpoly_discriminant_eq_root_differences hn B eigenvals hFactor]
  apply rootDifferenceDiscriminant_norm_bound eigenvals (2 * C)
  · nlinarith [norm_nonneg B]
  · intro i j _
    exact (NLASpectralBounds.charpoly_roots_distance_le_twice_norm B _ _ (hRoot i) (hRoot j)).trans
      (by linarith)

theorem charpoly_discriminant_norm_le_four_pow {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (hB : ‖B‖ ≤ 2) : ‖B.charpoly.discr‖ ≤ (4 : ℝ) ^ (n * (n - 1)) := by
  convert charpoly_discriminant_norm_bound hn B 2 hB using 1 <;> norm_num

theorem pencilDiscriminantPolynomial_norm_bound {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) (C : ℝ) (hB : ‖B + t • outerProduct u v‖ ≤ C) :
    ‖(pencilDiscriminantPolynomial B u v).eval t‖ ≤ (2 * C) ^ (n * (n - 1)) := by
  rw [pencilDiscriminantPolynomial_eval hn]
  exact charpoly_discriminant_norm_bound hn _ C hB

theorem pencilDiscriminantPolynomial_norm_le_eight_pow {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (t : ℂ) (hB : ‖B + t • outerProduct u v‖ ≤ 4) :
    ‖(pencilDiscriminantPolynomial B u v).eval t‖ ≤ (8 : ℝ) ^ (n * (n - 1)) := by
  convert pencilDiscriminantPolynomial_norm_bound hn B u v t 4 hB using 1 <;> norm_num

end DeterministicSpectralRegularisation

/-! Halted-trace uniqueness and the source-facing actual1700nm observed-vector cost. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators

theorem execute_halted_only_zero (p : Program) (s final : MachineState) (t : ℕ)
    (hh : Halted p s) (he : execute p t s = some final) : t = 0 ∧ final = s := by
  cases t with
  | zero => exact ⟨rfl, (Option.some.inj he).symm⟩
  | succ t =>
    change p[s.pc]? = some .halt at hh
    simp [execute, step, hh] at he

theorem execute_halted_trace_unique_of_le (p : Program) (s a b : MachineState) (t u : ℕ)
    (htu : t ≤ u) (heT : execute p t s = some a) (heU : execute p u s = some b)
    (hh : Halted p a) : t = u ∧ a = b := by
  have hCount : u = t + (u - t) := by omega
  rw [hCount, execute_add, heT, Option.bind_some] at heU
  have h := execute_halted_only_zero p a b (u - t) hh heU
  exact ⟨by omega, h.2.symm⟩

theorem execute_halted_trace_unique (p : Program) (s a b : MachineState) (t u : ℕ)
    (heT : execute p t s = some a) (heU : execute p u s = some b)
    (hhT : Halted p a) (hhU : Halted p b) : t = u ∧ a = b := by
  rcases le_total t u with h | h
  · exact execute_halted_trace_unique_of_le p s a b t u h heT heU hhT
  · have h' := execute_halted_trace_unique_of_le p s b a u t h heU heT hhU
    exact ⟨h'.1.symm, h'.2.symm⟩

/-- The stronger nm bound applies to every successful halted trace, so it also
strengthens the already proved uniform observed-vector endpoint. -/
theorem computationalSignDirections_halted_instruction_bound {m n : ℕ} (dyadic : Bool)
    (weights : Fin m → ℝ) (left right : Fin n → Fin m → ℂ) (s final : MachineState) (t : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs weights left right s)
    (hWeights : ∀ i, 0 ≤ weights i)
    (hLeft : ∀ i, 0 < ∑ j, Complex.normSq (left j i))
    (hRight : ∀ i, 0 < ∑ j, Complex.normSq (right j i))
    (he : execute (scaledTwoPassProgram dyadic) t s = some final)
    (hh : Halted (scaledTwoPassProgram dyadic) final) : t ≤ 1700 * n * m := by
  obtain ⟨k, u, other, heOther, hhOther, hScaled, hk, hL, hR, hMass, hOutside, hCount, hLimit, hMeta, hu⟩ :=
    scaledTwoPassProgram_correct dyadic m n (finiteWeightExtension weights)
      (finiteCoefficientExtension left) (finiteCoefficientExtension right) s hpc
      hInput.dimension hInput.coordinates hn
      (by intro i hi; simpa [finiteWeightExtension, hi] using hInput.weights ⟨i, hi⟩)
      (by intro i hi; simpa [finiteWeightExtension, hi] using hWeights ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hLeft ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hRight ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.left ⟨j, hj⟩ ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.right ⟨j, hj⟩ ⟨i, hi⟩)
  have hTime := (execute_halted_trace_unique _ s final other t u he heOther hh hhOther).1
  rw [hTime]
  exact scaledTwoPass_instruction_bound dyadic m n u hm hn hu

theorem computational_observed_sign_directions_nm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n)
    (left right : Fin m → EuclideanSpace ℂ (Fin n)) (s : MachineState) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) s)
    (hLeft : ∀ i, 0 < signEnergy (observedSignCoefficients left) i)
    (hRight : ∀ i, 0 < signEnergy (observedSignCoefficients right) i) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram true) t s = some final ∧ Halted (scaledTwoPassProgram true) final ∧
      ObservedProgramDirections left right final.memory k ∧ t ≤ 1700 * n * m := by
  obtain ⟨k, t, final, he, hh, hDirections, _⟩ :=
    computational_observed_sign_directions hn hmn left right s hpc hInput hLeft hRight
  refine ⟨k, t, final, he, hh, hDirections, ?_⟩
  exact computationalSignDirections_halted_instruction_bound true (fun _ : Fin m => (1 : ℝ))
    (fun j i => star (left i j)) (fun j i => star (right i j)) s final t hm hn hpc hInput
    (fun _ => by norm_num)
    (fun i => by simpa [signEnergy, observedSignCoefficients, List.sum_ofFn] using hLeft i)
    (fun i => by simpa [signEnergy, observedSignCoefficients, List.sum_ofFn] using hRight i) he hh

theorem computational_observed_sign_directions_from_accuracy_nm {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) (left right actualL actualR : Fin m → EuclideanSpace ℂ (Fin n))
    (hUnitL : ∀ i, ‖actualL i‖ = 1) (hUnitR : ∀ i, ‖actualR i‖ = 1)
    (hPhaseL : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (hPhaseR : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (s : MachineState) (hpc : s.pc = 0)
    (hInput : EncodedSignInputs (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) s) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram true) t s = some final ∧ Halted (scaledTwoPassProgram true) final ∧
      ObservedProgramDirections left right final.memory k ∧ t ≤ 1700 * n * m := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSmall : (1 / (100 * (n : ℝ) ^ 2) : ℝ) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * (n : ℝ) ^ 2)).mpr
    nlinarith
  apply computational_observed_sign_directions_nm hm hn hmn left right s hpc hInput
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseL i
    exact observed_sign_energy_pos_from_phase left i (actualL i) θ _ (hUnitL i) hTheta hClose hSmall
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseR i
    exact observed_sign_energy_pos_from_phase right i (actualR i) θ _ (hUnitR i) hTheta hClose hSmall

end DeterministicSpectralRegularisation

/-! Actual matrix-pencil discriminant multiplicity from constructed gcd, moving and stationary factors. -/

noncomputable section

namespace NLAPencilCollisionMultiplicity

open Polynomial NLAGcdPencilReduction
open scoped BigOperators

def reducedMovingDiscriminant (p q : Polynomial ℂ) : Polynomial ℂ :=
  NLACriticalResultant.movingDiscriminantPolynomial (movingNumerator p q) (movingDenominator p q)

def reducedStationaryResultant (p q : Polynomial ℂ) : Polynomial ℂ :=
  NLADiscriminantProduct.stationaryResultantPolynomial
    (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q)

def movingCriticalContribution (p q : Polynomial ℂ) (t0 : ℂ) : ℕ :=
  let f := movingNumerator p q
  let v := movingDenominator p q
  let R := NLACriticalResultant.criticalPolynomial f v
  ∑ w ∈ R.roots.toFinset,
    if v.eval w ≠ 0 ∧ f.eval w / v.eval w = t0 then R.rootMultiplicity w else 0

def stationaryCollisionContribution (p q : Polynomial ℂ) (t0 : ℂ) : ℕ :=
  let h := stationaryFactor p q
  let f := movingNumerator p q
  let v := movingDenominator p q
  ∑ w ∈ h.roots.toFinset,
    if v.eval w ≠ 0 ∧ f.eval w / v.eval w = t0 then h.rootMultiplicity w else 0

theorem reducedMovingDiscriminant_eval (p q : Polynomial ℂ) (hp : p.Monic) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (t : ℂ) :
    (reducedMovingDiscriminant p q).eval t =
      (movingNumerator p q - C t * movingDenominator p q).discr := by
  exact NLACriticalResultant.movingDiscriminantPolynomial_eval _ _
    (movingNumerator_monic p q hp) (reduced_natDegree_lt p q hp.ne_zero hq hdeg)
    (reduced_pair_coprime p q hq) t

theorem reduced_discriminant_factorization (p q g : Polynomial ℂ) (hp : p.Monic) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) :
    g = C (stationaryFactor p q).discr * reducedMovingDiscriminant p q *
      (reducedStationaryResultant p q) ^ 2 := by
  apply NLADiscriminantProduct.full_discriminant_polynomial_factorization
    (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q) g
    (reducedMovingDiscriminant p q) (stationaryFactor_monic p q hp.ne_zero)
    (movingNumerator_monic p q hp) (reduced_natDegree_lt p q hp.ne_zero hq hdeg)
  · intro t
    rw [stationary_mul_movingNumerator p q hp.ne_zero,
      stationary_mul_movingDenominator p q hp.ne_zero]
    exact hG t
  · exact reducedMovingDiscriminant_eval p q hp hq hdeg

theorem reducedStationaryResultant_eq_criticalValuePolynomial (p q : Polynomial ℂ) (hp : p ≠ 0) :
    reducedStationaryResultant p q = NLACriticalResultant.criticalValuePolynomial
      (movingNumerator p q) (movingDenominator p q) (stationaryFactor p q) := by
  simp only [reducedStationaryResultant, NLACriticalResultant.criticalValuePolynomial,
    (stationaryFactor_monic p q hp).leadingCoeff, one_pow, Polynomial.C_1, one_mul,
    NLADiscriminantProduct.stationaryResultantPolynomial, NLACriticalResultant.criticalValueFactor]
  rfl

theorem reducedStationaryResultant_rootMultiplicity (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (t0 : ℂ) : (reducedStationaryResultant p q).rootMultiplicity t0 =
      stationaryCollisionContribution p q t0 := by
  rw [reducedStationaryResultant_eq_criticalValuePolynomial p q hp]
  exact NLACriticalResultant.criticalValuePolynomial_rootMultiplicity _ _ _
    (stationaryFactor_ne_zero p q hp) (reduced_pair_coprime p q hq) t0

theorem reducedMovingDiscriminant_rootMultiplicity (p q : Polynomial ℂ) (hp : p.Monic) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (t0 : ℂ) :
    (reducedMovingDiscriminant p q).rootMultiplicity t0 = movingCriticalContribution p q t0 := by
  exact NLACriticalResultant.movingDiscriminantPolynomial_rootMultiplicity _ _
    (movingNumerator_monic p q hp) (reduced_natDegree_lt p q hp.ne_zero hq hdeg)
    (reduced_pair_coprime p q hq) t0

theorem actual_discriminant_polynomial_ne_zero (p q g : Polynomial ℂ) (hp : p.Monic)
    (hSimple : p.Separable) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) : g ≠ 0 := by
  have hPos : 0 < p.natDegree := (Nat.zero_le q.natDegree).trans_lt hdeg
  have hDiscNe : p.discr ≠ 0 := by
    intro he
    exact (DeterministicSpectralRegularisation.monic_discriminant_zero_iff_not_separable p hp hPos).mp he hSimple
  intro hg
  have h := hG 0
  simp only [hg, eval_zero, map_zero, zero_mul, sub_zero] at h
  exact hDiscNe h.symm

/-- Exact multiplicity at every parameter, including tied critical values and
moving/stationary collisions. All factors are constructed by the actual gcd. -/
theorem actual_discriminant_rootMultiplicity (p q g : Polynomial ℂ) (hp : p.Monic)
    (hSimple : p.Separable) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (t0 : ℂ) :
    g.rootMultiplicity t0 = movingCriticalContribution p q t0 +
      2 * stationaryCollisionContribution p q t0 := by
  have hGNe := actual_discriminant_polynomial_ne_zero p q g hp hSimple hdeg hG
  have hFactor := reduced_discriminant_factorization p q g hp hq hdeg hG
  have hProductNe : C (stationaryFactor p q).discr * reducedMovingDiscriminant p q *
      (reducedStationaryResultant p q) ^ 2 ≠ 0 := by rw [← hFactor]; exact hGNe
  have hFirstNe := left_ne_zero_of_mul hProductNe
  have hSNe : reducedStationaryResultant p q ≠ 0 := by
    intro he
    simp [he] at hProductNe
  rw [hFactor, rootMultiplicity_mul hProductNe, rootMultiplicity_mul hFirstNe, rootMultiplicity_C,
    pow_two, rootMultiplicity_mul (mul_ne_zero hSNe hSNe),
    reducedStationaryResultant_rootMultiplicity p q hp.ne_zero hq,
    reducedMovingDiscriminant_rootMultiplicity p q hp hq hdeg]
  omega

/-- Specialization to the manuscript's actual rank-one matrix pencil. There is
no supplied reduced factor, root enumeration, or discriminant evaluation oracle. -/
theorem matrix_pencil_discriminant_rootMultiplicity {n : ℕ} (hn : 1 ≤ n)
    (B : DeterministicSpectralRegularisation.CMatrix n) (hSimple : B.charpoly.Separable)
    (u v : Fin n → ℂ)
    (hq : DeterministicSpectralRegularisation.rankOnePencilCoefficient B u v ≠ 0) (t0 : ℂ) :
    (DeterministicSpectralRegularisation.pencilDiscriminantPolynomial B u v).rootMultiplicity t0 =
      movingCriticalContribution B.charpoly (DeterministicSpectralRegularisation.rankOnePencilCoefficient B u v) t0 +
      2 * stationaryCollisionContribution B.charpoly (DeterministicSpectralRegularisation.rankOnePencilCoefficient B u v) t0 := by
  apply actual_discriminant_rootMultiplicity _ _ _ B.charpoly_monic hSimple hq
  · simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      DeterministicSpectralRegularisation.rankOnePencilCoefficient_natDegree hn B u v
  · intro t
    rw [DeterministicSpectralRegularisation.pencilDiscriminantPolynomial_eval hn,
      DeterministicSpectralRegularisation.charpoly_rankOne_affine]

theorem matrix_pencil_discriminant_constant_of_zero_coefficient {n : ℕ} (hn : 1 ≤ n)
    (B : DeterministicSpectralRegularisation.CMatrix n) (u v : Fin n → ℂ)
    (hq : DeterministicSpectralRegularisation.rankOnePencilCoefficient B u v = 0) :
    DeterministicSpectralRegularisation.pencilDiscriminantPolynomial B u v = C B.charpoly.discr := by
  apply Polynomial.funext
  intro t
  rw [DeterministicSpectralRegularisation.pencilDiscriminantPolynomial_eval hn,
    DeterministicSpectralRegularisation.charpoly_rankOne_affine, hq]
  simp

theorem matrix_pencil_discriminant_no_roots_of_zero_coefficient {n : ℕ} (hn : 1 ≤ n)
    (B : DeterministicSpectralRegularisation.CMatrix n) (hSimple : B.charpoly.Separable)
    (u v : Fin n → ℂ)
    (hq : DeterministicSpectralRegularisation.rankOnePencilCoefficient B u v = 0) (t : ℂ) :
    (DeterministicSpectralRegularisation.pencilDiscriminantPolynomial B u v).eval t ≠ 0 := by
  rw [matrix_pencil_discriminant_constant_of_zero_coefficient hn B u v hq, eval_C]
  intro he
  apply (DeterministicSpectralRegularisation.monic_discriminant_zero_iff_not_separable
    B.charpoly B.charpoly_monic (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)).mp he hSimple

end NLAPencilCollisionMultiplicity

end

/-! Analytic moving-branch continuation and the marked actual stationary-resultant collision. -/

noncomputable section

namespace NLAMovingEigenbranch

open Polynomial Filter Set
open scoped Topology

/-- A branch that starts off the stationary factor cannot switch to it.
This uses analytic continuation on the actual parameter disk. -/
theorem analytic_branch_stays_moving (h f v : Polynomial ℂ) (φ : ℂ → ℂ)
    (R : ℝ) (hR : 0 < R) (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R))
    (hStart : h.eval (φ 0) ≠ 0)
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R,
      h.eval (φ t) * (f.eval (φ t) - t * v.eval (φ t)) = 0) :
    ∀ t ∈ Metric.ball (0 : ℂ) R, f.eval (φ t) - t * v.eval (φ t) = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  have hAnalytic : AnalyticOnNhd ℂ (fun t => f.eval (φ t) - t * v.eval (φ t))
      (Metric.ball 0 R) := by
    intro t ht
    exact ((NLALocalRamification.polynomial_eval_analyticAt f (φ t)).comp (ha t ht)).sub
      ((analyticAt_id).mul ((NLALocalRamification.polynomial_eval_analyticAt v (φ t)).comp (ha t ht)))
  have hContinuous : ContinuousAt (fun t => h.eval (φ t)) 0 :=
    (NLALocalRamification.polynomial_eval_analyticAt h (φ 0)).continuousAt.comp (ha 0 h0).continuousAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ), f.eval (φ t) - t * v.eval (φ t) = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0,
      hContinuous.eventually (eventually_ne_nhds hStart)] with t ht hNonzero
    exact (mul_eq_zero.mp (hBranch t ht)).resolve_left hNonzero
  exact hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected h0 hNear

theorem moving_branch_has_rational_value (f v : Polynomial ℂ) (hcop : IsCoprime f v)
    (t w : ℂ) (hRoot : f.eval w - t * v.eval w = 0) :
    v.eval w ≠ 0 ∧ f.eval w / v.eval w = t := by
  have hNonzero : v.eval w ≠ 0 := by
    intro hv
    have hf : f.eval w = 0 := by simpa [hv] using hRoot
    obtain ⟨a, b, hab⟩ := hcop
    have he := congrArg (fun p : Polynomial ℂ => p.eval w) hab
    simp [hf, hv] at he
  exact ⟨hNonzero, (div_eq_iff hNonzero).mpr (sub_eq_zero.mp hRoot)⟩

theorem stationaryResultantPolynomial_root_of_coincidence (h f v : Polynomial ℂ)
    (hh : h.Monic) (t w : ℂ) (hStationary : h.eval w = 0)
    (hMoving : f.eval w - t * v.eval w = 0) :
    (NLADiscriminantProduct.stationaryResultantPolynomial h f v).eval t = 0 := by
  rw [NLADiscriminantProduct.stationaryResultantPolynomial, eval_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_zero
  apply Multiset.mem_map.mpr
  refine ⟨w, (mem_roots hh.ne_zero).mpr hStationary, ?_⟩
  simpa only [Function.comp_apply, eval_sub, eval_mul, eval_X, eval_C] using hMoving

/-- A captured stationary point contributes to the actual squared resultant,
with its rational parameter identified; a separate global count is still needed. -/
theorem captured_stationary_branch_resultant (h f v : Polynomial ℂ) (hh : h.Monic)
    (hcop : IsCoprime f v) (φ : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R)) (hStart : h.eval (φ 0) ≠ 0)
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R,
      h.eval (φ t) * (f.eval (φ t) - t * v.eval (φ t)) = 0)
    (t w : ℂ) (ht : ‖t‖ < R) (hAt : φ t = w) (hStationary : h.eval w = 0) :
    v.eval w ≠ 0 ∧ f.eval w / v.eval w = t ∧
      (NLADiscriminantProduct.stationaryResultantPolynomial h f v).eval t = 0 := by
  have hMoving := analytic_branch_stays_moving h f v φ R hR ha hStart hBranch t
    (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  rw [hAt] at hMoving
  obtain ⟨hNonzero, hValue⟩ := moving_branch_has_rational_value f v hcop t w hMoving
  exact ⟨hNonzero, hValue, stationaryResultantPolynomial_root_of_coincidence h f v hh t w hStationary hMoving⟩

open DeterministicSpectralRegularisation NLAGcdPencilReduction
open scoped Matrix.Norms.L2Operator

theorem matrix_eigenbranch_stays_moving {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i : Fin n)
    (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0)
    (φ : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hφ0 : φ 0 = eigenvals i)
    (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R))
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R, (B + t • outerProduct u v).charpoly.IsRoot (φ t)) :
    ∀ t ∈ Metric.ball (0 : ℂ) R,
      (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).eval (φ t) -
        t * (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (φ t) = 0 := by
  apply analytic_branch_stays_moving
    (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v)) _ _ φ R hR ha
  · rw [hφ0]
    intro hStationary
    have hQ := (stationary_root_is_common B.charpoly (rankOnePencilCoefficient B u v)
      B.charpoly_monic.ne_zero (eigenvals i) hStationary).2
    exact hOverlap ((rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals
      hXW hWX hB hSimple u v i).mp hQ)
  · intro t ht
    have hRoot := hBranch t ht
    rw [charpoly_rankOne_affine, pencil_factorization B.charpoly (rankOnePencilCoefficient B u v)
      B.charpoly_monic.ne_zero] at hRoot
    simpa only [Polynomial.IsRoot, eval_mul, eval_sub, eval_C] using hRoot

/-- The marked degree-one Koebe collision is a zero of the actual reduced
stationary resultant, rather than just an unspecified multiple characteristic root. -/
theorem marked_univalent_branch_stationary_resultant {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i j : Fin n) (hji : j ≠ i)
    (φ : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hφ0 : φ 0 = eigenvals i)
    (ha : AnalyticOnNhd ℂ φ (Metric.ball 0 R)) (hinj : Set.InjOn φ (Metric.ball 0 R))
    (hBranch : ∀ t ∈ Metric.ball (0 : ℂ) R, (B + t • outerProduct u v).charpoly.IsRoot (φ t))
    (hMarked : 4 * ‖eigenvals j - eigenvals i‖ < R * ‖projectorOverlap (basisProjector X W i) u v‖) :
    ∃ t : ℂ, ‖t‖ < R ∧ φ t = eigenvals j ∧
      (NLADiscriminantProduct.stationaryResultantPolynomial
        (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v))
        (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v))).eval t = 0 := by
  have hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0 := by
    intro he
    simp only [he, norm_zero, mul_zero] at hMarked
    linarith [norm_nonneg (eigenvals j - eigenvals i)]
  obtain ⟨t, ht, hAt, hStationaryOverlap⟩ := marked_univalent_eigenbranch_hits_stationary
    B X W eigenvals hXW hWX hB hSimple u v i j hji φ R hR hφ0 ha hinj hBranch hMarked
  have hOldRoot : B.charpoly.eval (eigenvals j) = 0 :=
    (isRoot_of_diagonalization_iff B X W eigenvals hWX hB (eigenvals j)).mpr ⟨j, rfl⟩
  have hQ := (rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals
    hXW hWX hB hSimple u v j).mpr hStationaryOverlap
  have hStationary := common_root_stationary B.charpoly (rankOnePencilCoefficient B u v)
    (eigenvals j) hOldRoot hQ
  have hMoving := matrix_eigenbranch_stays_moving B X W eigenvals hXW hWX hB hSimple
    u v i hOverlap φ R hR hφ0 ha hBranch t (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  rw [hAt] at hMoving
  exact ⟨t, ht, hAt, stationaryResultantPolynomial_root_of_coincidence _ _ _
    (stationaryFactor_monic B.charpoly _ B.charpoly_monic.ne_zero) t (eigenvals j) hStationary hMoving⟩

end NLAMovingEigenbranch

end

/-! Actual open connected plane domains remain path connected after finite punctures, and regular-radius choice. -/

noncomputable section

namespace NLAPlanePunctures

open Set Metric Topology

theorem finite_compl_isPathConnected (C : Set ℂ) (hC : C.Finite) :
    IsPathConnected Cᶜ := by
  apply hC.countable.isPathConnected_compl_of_one_lt_rank
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

theorem finite_compl_dense (C : Set ℂ) (hC : C.Finite) : Dense Cᶜ :=
  hC.countable.dense_compl ℝ

theorem open_subset_closure_diff_finite (U C : Set ℂ) (hU : IsOpen U) (hC : C.Finite) :
    U ⊆ closure (U \ C) := by
  intro z hz
  exact hU.inter_closure ⟨hz, finite_compl_dense C hC z⟩

theorem open_diff_finite_nonempty (U C : Set ℂ) (hU : IsOpen U)
    (hUne : U.Nonempty) (hC : C.Finite) : (U \ C).Nonempty := by
  obtain ⟨z, hzU, hzC⟩ := (finite_compl_dense C hC).inter_open_nonempty U hU hUne
  exact ⟨z, hzU, hzC⟩

/-- Transfer the countable-complement theorem through the actual ball
homeomorphism. The deleted set need not be contained in the ball. -/
theorem ball_diff_finite_isPathConnected (c : ℂ) (r : ℝ) (hr : 0 < r)
    (C : Set ℂ) (hC : C.Finite) : IsPathConnected (ball c r \ C) := by
  let e := OpenPartialHomeomorph.univBall (E := ℂ) c r
  have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have htarget : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hinj : Function.Injective e := by
    intro x y hxy
    exact e.injOn (by rw [hsource]; trivial) (by rw [hsource]; trivial) hxy
  have hpre : (e ⁻¹' C).Finite := hC.preimage hinj.injOn
  have himage : e '' (e ⁻¹' C)ᶜ = ball c r \ C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨htarget ▸ e.map_source (by rw [hsource]; trivial), hw⟩
    · intro hz
      have hzt : z ∈ e.target := htarget.symm ▸ hz.1
      refine ⟨e.symm z, ?_, e.right_inv hzt⟩
      change e (e.symm z) ∉ C
      rw [e.right_inv hzt]
      exact hz.2
  rw [← himage]
  exact (finite_compl_isPathConnected _ hpre).image
    (OpenPartialHomeomorph.continuous_univBall c r)

/-- Connected components are closed relative to their ambient subset, even
when that ambient subset is open rather than closed in the plane. -/
theorem closure_connectedComponentIn_inter_subset (V : Set ℂ) (a : ℂ) (ha : a ∈ V) :
    closure (connectedComponentIn V a) ∩ V ⊆ connectedComponentIn V a := by
  intro z hz
  have hzSub : (⟨z, hz.2⟩ : V) ∈ closure (connectedComponent (⟨a, ha⟩ : V)) := by
    apply closure_subtype.mpr
    simpa only [connectedComponentIn_eq_image ha] using hz.1
  rw [isClosed_connectedComponent.closure_eq] at hzSub
  rw [connectedComponentIn_eq_image ha]
  exact ⟨⟨z, hz.2⟩, hzSub, rfl⟩

/-- The deleted finite set may meet or lie outside U. Nonemptiness of the
punctured set is derived from U being nonempty and open. -/
theorem open_connected_diff_finite_isPathConnected (U C : Set ℂ) (hU : IsOpen U)
    (hconn : IsConnected U) (hC : C.Finite) : IsPathConnected (U \ C) := by
  obtain ⟨a, ha⟩ := open_diff_finite_nonempty U C hU hconn.nonempty hC
  let V := U \ C
  let K := connectedComponentIn V a
  have haV : a ∈ V := ha
  have haK : a ∈ K := mem_connectedComponentIn haV
  have hKV : K ⊆ V := connectedComponentIn_subset V a
  have hWopen : IsOpen (closure K ∩ U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz.2
    obtain ⟨w, hwBall, hwK⟩ := mem_closure_iff.mp hz.1 (ball z r)
      isOpen_ball (mem_ball_self hr)
    have hBallConn := (ball_diff_finite_isPathConnected z r hr C hC).isConnected.isPreconnected
    have hUnion : IsPreconnected (K ∪ (ball z r \ C)) :=
      isPreconnected_connectedComponentIn.union w hwK ⟨hwBall, (hKV hwK).2⟩ hBallConn
    have hUnionV : K ∪ (ball z r \ C) ⊆ V := by
      intro b hb
      rcases hb with hb | hb
      · exact hKV hb
      · exact ⟨hball hb.1, hb.2⟩
    have hBallK : ball z r \ C ⊆ K := by
      intro b hb
      exact hUnion.subset_connectedComponentIn (Or.inl haK) hUnionV (Or.inr hb)
    have hBallClosure : ball z r ⊆ closure K :=
      (open_subset_closure_diff_finite _ _ isOpen_ball hC).trans (closure_mono hBallK)
    exact Filter.mem_of_superset (ball_mem_nhds z hr) (subset_inter hBallClosure hball)
  have hUClosure : U ⊆ closure K ∩ U := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset hWopen
    · exact ⟨a, ha.1, subset_closure haK, ha.1⟩
    · intro z hz
      exact ⟨closure_minimal inter_subset_left isClosed_closure hz.1, hz.2⟩
  have hVK : V ⊆ K := by
    intro z hz
    exact closure_connectedComponentIn_inter_subset V a haV ⟨(hUClosure hz.1).1, hz⟩
  have hVconn : IsConnected V := by
    rw [← Subset.antisymm hKV hVK]
    exact isConnected_connectedComponentIn_iff.mpr haV
  letI : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ hr => isPathConnected_ball hr)
  exact ((hU.inter hC.isClosed.isOpen_compl).isConnected_iff_isPathConnected).mp hVconn

theorem open_connected_diff_finite_isConnected (U C : Set ℂ) (hU : IsOpen U)
    (hconn : IsConnected U) (hC : C.Finite) : IsConnected (U \ C) :=
  (open_connected_diff_finite_isPathConnected U C hU hconn hC).isConnected

/-- The chosen radius is strictly between r and 2r and misses every specified
modulus. The finite set may include zero and may be empty. -/
theorem exists_radius_avoiding_finite (C : Set ℂ) (hC : C.Finite) (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, r < R ∧ R < 2 * r ∧ ∀ c ∈ C, ‖c‖ ≠ R := by
  have hNorms : (norm '' C).Finite := hC.image norm
  have hdense : Dense (norm '' C)ᶜ := hNorms.countable.dense_compl ℝ
  have hr2 : r < 2 * r := by simpa only [two_mul] using lt_add_of_pos_right r hr
  obtain ⟨R, hR, hRC⟩ := hdense.inter_open_nonempty (Ioo r (2 * r)) isOpen_Ioo (nonempty_Ioo.mpr hr2)
  exact ⟨R, hR.1, hR.2, fun c hc heq => hRC ⟨c, hc, heq⟩⟩

theorem exists_circle_disjoint_finite (C : Set ℂ) (hC : C.Finite) (r : ℝ) (hr : 0 < r) :
    ∃ R : ℝ, r < R ∧ R < 2 * r ∧ Disjoint (sphere (0 : ℂ) R) C := by
  obtain ⟨R, hrR, hRr, hAvoid⟩ := exists_radius_avoiding_finite C hC r hr
  refine ⟨R, hrR, hRr, Set.disjoint_left.mpr ?_⟩
  intro z hz hzC
  exact hAvoid z hzC (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)

end NLAPlanePunctures

end

/-! Actual disk-component regular covering, finite fibers and transitive fundamental-group monodromy. -/

noncomputable section

namespace NLAComponentMonodromy

open Set Topology Function
open NLAProperRationalMap NLARationalCover

theorem covering_monodromy_transitive {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace E] {f : E → X}
    (hf : IsCoveringMap f) (x : X) (a b : f ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x, hf.monodromyPerm x γ a = b := by
  let Γ : Path.Homotopic.Quotient a.val b.val :=
    .mk (PathConnectedSpace.somePath a.val b.val)
  let γ : Path.Homotopic.Quotient x x :=
    (Γ.map ⟨f, hf.continuous⟩).cast a.property.symm b.property.symm
  refine ⟨FundamentalGroup.fromArrow γ, ?_⟩
  change hf.monodromy γ a = b
  apply hf.monodromy_eq_of_map_eq Γ
  apply eq_of_heq
  exact ((Path.Homotopic.Quotient.cast_heq a.property b.property).trans
    (Path.Homotopic.Quotient.cast_heq a.property.symm b.property.symm)).symm

theorem finite_fibers_restrictPreimage {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {f : E → X} (hfin : ∀ x, (f ⁻¹' {x}).Finite)
    (s : Set X) (x : s) : ((s.restrictPreimage f) ⁻¹' {x}).Finite := by
  have h := Set.Finite.preimage (f := (Subtype.val : (f ⁻¹' s) → E))
    Subtype.coe_injective.injOn (hfin x.val)
  apply h.subset
  intro z hz
  exact congrArg Subtype.val hz

theorem proper_restrictPreimage_of_finite_fibers {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {f : E → X} (hf : IsProperMap f)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) (s : Set X) :
    IsProperMap (s.restrictPreimage f) := by
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hf.continuous.restrictPreimage, hf.isClosedMap.restrictPreimage s,
      fun x => (finite_fibers_restrictPreimage hfin s x).isCompact⟩

theorem covering_restrict_clopen {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [T2Space E] {f : E → X}
    (hf : IsCoveringMap f) (hproper : IsProperMap f)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) (s : Set E) (hs : IsClopen s) :
    IsCoveringMap (fun z : s => f z.val) := by
  have hloc : IsLocalHomeomorph (fun z : s => f z.val) :=
    hf.isLocalHomeomorph.comp hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hfinite (x : X) : ((fun z : s => f z.val) ⁻¹' {x}).Finite :=
    Set.Finite.preimage (f := (Subtype.val : s → E)) Subtype.coe_injective.injOn (hfin x)
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (hproper.restrict hs.isClosed).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => hfinite x) hloc.isLocalHomeomorphOn

def diskPreimage (p q : Polynomial ℂ) (r : ℝ) : Set (PoleFreeDomain q) :=
  rationalMap p q ⁻¹' Metric.ball 0 r

def diskRegularValues (p q : Polynomial ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball 0 r ∩ regularValues p q

def diskRegularForget (p q : Polynomial ℂ) (r : ℝ)
    (z : rationalMap p q ⁻¹' diskRegularValues p q r) : diskPreimage p q r :=
  ⟨z.val, z.property.1⟩

def componentRegularSet (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r) :
    Set (rationalMap p q ⁻¹' diskRegularValues p q r) :=
  diskRegularForget p q r ⁻¹' connectedComponent z₀

def componentRegularMap (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r)
    (z : componentRegularSet p q r z₀) : diskRegularValues p q r :=
  (diskRegularValues p q r).restrictPreimage (rationalMap p q) z.val

theorem diskPreimage_open (p q : Polynomial ℂ) (r : ℝ) : IsOpen (diskPreimage p q r) :=
  Metric.isOpen_ball.preimage (rationalMap_continuous p q)

theorem diskRegularForget_continuous (p q : Polynomial ℂ) (r : ℝ) :
    Continuous (diskRegularForget p q r) :=
  continuous_subtype_val.subtype_mk _

theorem componentRegularSet_clopen (p q : Polynomial ℂ) (r : ℝ)
    (z₀ : diskPreimage p q r) : IsClopen (componentRegularSet p q r z₀) := by
  letI : LocallyConnectedSpace (PoleFreeDomain q) := (poleFreeDomain_open q).locallyConnectedSpace
  letI : LocallyConnectedSpace (diskPreimage p q r) := (diskPreimage_open p q r).locallyConnectedSpace
  exact isClopen_connectedComponent.preimage (diskRegularForget_continuous p q r)

theorem componentRegularMap_isCoveringMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) : IsCoveringMap (componentRegularMap p q r z₀) := by
  have hcov : IsCoveringMap ((diskRegularValues p q r).restrictPreimage (rationalMap p q)) :=
    ((rationalMap_coveringOn_regularValues p q hq hdeg hcop).mono inter_subset_right).isCoveringMap_restrictPreimage
  have hprop : IsProperMap ((diskRegularValues p q r).restrictPreimage (rationalMap p q)) :=
    proper_restrictPreimage_of_finite_fibers (rationalMap_isProperMap p q hq hdeg hcop)
      (rationalMap_finite_fibers p q hdeg) _
  exact covering_restrict_clopen hcov hprop
    (finite_fibers_restrictPreimage (rationalMap_finite_fibers p q hdeg) _)
    (componentRegularSet p q r z₀) (componentRegularSet_clopen p q r z₀)

def criticalPreimage (p q : Polynomial ℂ) : Set ℂ :=
  {z | q.eval z ≠ 0 ∧ rationalValue p q z ∈ criticalValues p q}

theorem criticalPreimage_finite (p q : Polynomial ℂ) (hdeg : q.degree < p.degree) :
    (criticalPreimage p q).Finite := by
  have hfinite := (criticalValues_finite p q).biUnion
    (fun t _ => (fiberPolynomial p q t).rootSet_finite ℂ)
  apply hfinite.subset
  intro z hz
  refine mem_biUnion hz.2 ?_
  apply (Polynomial.mem_rootSet_of_ne (fiberPolynomial_ne_zero p q hdeg _)).mpr
  simp [Polynomial.coe_aeval_eq_eval, fiberPolynomial, rationalValue,
    div_mul_cancel₀ _ hz.1]

def diskPlaneInclusion (p q : Polynomial ℂ) (r : ℝ)
    (z : diskPreimage p q r) : ℂ := z.val.val

theorem diskPlaneInclusion_isOpenEmbedding (p q : Polynomial ℂ) (r : ℝ) :
    Topology.IsOpenEmbedding (diskPlaneInclusion p q r) :=
  (poleFreeDomain_open q).isOpenEmbedding_subtypeVal.comp
    (diskPreimage_open p q r).isOpenEmbedding_subtypeVal

def planeComponent (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r) : Set ℂ :=
  diskPlaneInclusion p q r '' connectedComponent z₀

theorem planeComponent_open (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r) :
    IsOpen (planeComponent p q r z₀) := by
  letI : LocallyConnectedSpace (PoleFreeDomain q) := (poleFreeDomain_open q).locallyConnectedSpace
  letI : LocallyConnectedSpace (diskPreimage p q r) := (diskPreimage_open p q r).locallyConnectedSpace
  exact (diskPlaneInclusion_isOpenEmbedding p q r).isOpenMap _ isOpen_connectedComponent

theorem planeComponent_connected (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r) :
    IsConnected (planeComponent p q r z₀) :=
  isConnected_connectedComponent.image _ (diskPlaneInclusion_isOpenEmbedding p q r).continuous.continuousOn

def componentPlaneInclusion (p q : Polynomial ℂ) (r : ℝ) (z₀ : diskPreimage p q r)
    (z : componentRegularSet p q r z₀) : ℂ := z.val.val.val

theorem componentPlaneInclusion_isEmbedding (p q : Polynomial ℂ) (r : ℝ)
    (z₀ : diskPreimage p q r) : Topology.IsEmbedding (componentPlaneInclusion p q r z₀) :=
  Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)

theorem componentPlaneInclusion_range (p q : Polynomial ℂ) (r : ℝ)
    (z₀ : diskPreimage p q r) :
    range (componentPlaneInclusion p q r z₀) = planeComponent p q r z₀ \ criticalPreimage p q := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨diskRegularForget p q r w.val, w.property, rfl⟩, ?_⟩
    exact fun hbad => w.val.property.2 hbad.2
  · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
    have hreg : rationalMap p q w.val ∈ regularValues p q := by
      intro hbad
      exact hnot ⟨w.val.property, hbad⟩
    let v : rationalMap p q ⁻¹' diskRegularValues p q r := ⟨w.val, w.property, hreg⟩
    exact ⟨⟨v, hw⟩, rfl⟩

theorem componentRegularSet_pathConnectedSpace (p q : Polynomial ℂ)
    (hdeg : q.degree < p.degree) (r : ℝ)
    (z₀ : diskPreimage p q r) : PathConnectedSpace (componentRegularSet p q r z₀) := by
  apply pathConnectedSpace_iff_univ.mpr
  apply (componentPlaneInclusion_isEmbedding p q r z₀).isInducing.isPathConnected_iff.mpr
  rw [image_univ, componentPlaneInclusion_range]
  exact NLAPlanePunctures.open_connected_diff_finite_isPathConnected _ _
    (planeComponent_open p q r z₀) (planeComponent_connected p q r z₀) (criticalPreimage_finite p q hdeg)

theorem componentRegularMap_monodromy_transitive (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (x : diskRegularValues p q r)
    (a b : componentRegularMap p q r z₀ ⁻¹' {x}) :
    ∃ γ : FundamentalGroup (diskRegularValues p q r) x,
      (componentRegularMap_isCoveringMap p q hq hdeg hcop r z₀).monodromyPerm x γ a = b := by
  letI := componentRegularSet_pathConnectedSpace p q hdeg r z₀
  exact covering_monodromy_transitive (componentRegularMap_isCoveringMap p q hq hdeg hcop r z₀) x a b

theorem diskRegularValues_pathConnectedSpace (p q : Polynomial ℂ) (r : ℝ) (hr : 0 < r) :
    PathConnectedSpace (diskRegularValues p q r) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have hball : IsConnected (Metric.ball (0 : ℂ) r) :=
    ⟨⟨0, by simpa using hr⟩, (convex_ball (0 : ℂ) r).isPreconnected⟩
  exact NLAPlanePunctures.open_connected_diff_finite_isPathConnected _ _
    Metric.isOpen_ball hball (criticalValues_finite p q)

theorem componentRegularMap_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) : Surjective (componentRegularMap p q r z₀) := by
  have hz : ‖rationalMap p q z₀.val‖ < r := by
    simpa only [diskPreimage, mem_preimage, Metric.mem_ball, dist_zero_right] using z₀.property
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  letI := diskRegularValues_pathConnectedSpace p q r hr
  letI := componentRegularSet_pathConnectedSpace p q hdeg r z₀
  let e : componentRegularSet p q r z₀ := Classical.choice inferInstance
  intro x
  obtain ⟨z, hz⟩ := (componentRegularMap_isCoveringMap p q hq hdeg hcop r z₀).comp_subtypeVal_pathComponent_surjective e x
  exact ⟨z.val, hz⟩

theorem componentRegularMap_finite_fibers (p q : Polynomial ℂ)
    (hdeg : q.degree < p.degree) (r : ℝ) (z₀ : diskPreimage p q r)
    (x : diskRegularValues p q r) :
    (componentRegularMap p q r z₀ ⁻¹' {x}).Finite := by
  exact Set.Finite.preimage (f := (Subtype.val : componentRegularSet p q r z₀ → _))
    Subtype.coe_injective.injOn
    (finite_fibers_restrictPreimage (rationalMap_finite_fibers p q hdeg) _ x)

theorem componentRegularMap_isProperMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) : IsProperMap (componentRegularMap p q r z₀) := by
  exact (proper_restrictPreimage_of_finite_fibers (rationalMap_isProperMap p q hq hdeg hcop)
    (rationalMap_finite_fibers p q hdeg) (diskRegularValues p q r)).restrict
    (componentRegularSet_clopen p q r z₀).isClosed

theorem componentRegularMap_fiber_card_pos (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (x : diskRegularValues p q r) :
    0 < Nat.card (componentRegularMap p q r z₀ ⁻¹' {x}) := by
  letI := (componentRegularMap_finite_fibers p q hdeg r z₀ x).to_subtype
  obtain ⟨z, hz⟩ := componentRegularMap_surjective p q hq hdeg hcop r z₀ x
  letI : Nonempty (componentRegularMap p q r z₀ ⁻¹' {x}) := ⟨⟨z, hz⟩⟩
  exact Nat.card_pos

theorem componentRegularMap_fiber_card_constant (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (x y : diskRegularValues p q r) :
    Nat.card (componentRegularMap p q r z₀ ⁻¹' {x}) =
      Nat.card (componentRegularMap p q r z₀ ⁻¹' {y}) := by
  have hz : ‖rationalMap p q z₀.val‖ < r := by
    simpa only [diskPreimage, mem_preimage, Metric.mem_ball, dist_zero_right] using z₀.property
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  letI := diskRegularValues_pathConnectedSpace p q r hr
  let γ : Path.Homotopic.Quotient x y := .mk (PathConnectedSpace.somePath x y)
  let hf := componentRegularMap_isCoveringMap p q hq hdeg hcop r z₀
  exact Nat.card_congr (Equiv.ofBijective (hf.monodromy γ) (hf.monodromy_bijective γ))

theorem componentRegularMap_fiber_card_le_degree (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (x : diskRegularValues p q r) :
    Nat.card (componentRegularMap p q r z₀ ⁻¹' {x}) ≤ p.natDegree := by
  letI := (rationalMap_finite_fibers p q hdeg x.val).to_subtype
  let i : (componentRegularMap p q r z₀ ⁻¹' {x}) → rationalMap p q ⁻¹' {x.val} :=
    fun z => ⟨z.val.val.val, congrArg Subtype.val z.property⟩
  have hi : Injective i := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : rationalMap p q ⁻¹' {x.val} => z.val) hab
  calc
    Nat.card (componentRegularMap p q r z₀ ⁻¹' {x}) ≤ Nat.card (rationalMap p q ⁻¹' {x.val}) :=
      Nat.card_le_card_of_injective i hi
    _ = p.natDegree := rationalMap_regular_fiber_card p q hq hdeg hcop x.val x.property.2

end NLAComponentMonodromy

end

/-! Explicit slit-plane contraction, openness, puncture exclusion and simple connectedness. -/

noncomputable section

namespace NLASlitPlane

open Set ContinuousMap

/-- Remove the closed rightward horizontal ray starting at each puncture. -/
def slitPlane (C : Set ℂ) : Set ℂ :=
  {z | ∀ c ∈ C, z.im = c.im → z.re < c.re}

abbrev SlitDomain (C : Set ℂ) := {z : ℂ // z ∈ slitPlane C}

def clampValue (a : ℝ) (z : ℂ) : ℂ := ⟨min z.re a, z.im⟩

def horizontalValue (a t : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - t) * z.re + t * min z.re a, z.im⟩

def finalValue (a t : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - t) * min z.re a + t * a, (1 - t) * z.im⟩

theorem clampValue_mem (C : Set ℂ) (a : ℝ) (z : ℂ) (hz : z ∈ slitPlane C) :
    clampValue a z ∈ slitPlane C := by
  intro c hc him
  exact (min_le_left z.re a).trans_lt (hz c hc him)

theorem horizontalValue_mem (C : Set ℂ) (a t : ℝ) (ht : 0 ≤ t)
    (z : ℂ) (hz : z ∈ slitPlane C) : horizontalValue a t z ∈ slitPlane C := by
  intro c hc him
  have hOriginal := hz c hc him
  have hProduct := mul_nonneg ht (sub_nonneg.mpr (min_le_left z.re a))
  change (1 - t) * z.re + t * min z.re a < c.re
  nlinarith

theorem finalValue_mem (C : Set ℂ) (a t : ℝ) (ht : t ≤ 1)
    (hBelow : ∀ c ∈ C, a < c.re) (z : ℂ) : finalValue a t z ∈ slitPlane C := by
  intro c hc _
  have hProduct := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (min_le_right z.re a))
  have hBound := hBelow c hc
  change (1 - t) * min z.re a + t * a < c.re
  nlinarith

theorem basepoint_mem (C : Set ℂ) (a : ℝ) (hBelow : ∀ c ∈ C, a < c.re) :
    (a : ℂ) ∈ slitPlane C := by
  intro c hc _
  exact hBelow c hc

def clampMap (C : Set ℂ) (a : ℝ) : C(SlitDomain C, SlitDomain C) where
  toFun z := ⟨clampValue a z, clampValue_mem C a z z.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [clampValue, Complex.mk_eq_add_mul_I]
    fun_prop

def horizontalHomotopy (C : Set ℂ) (a : ℝ) :
    (ContinuousMap.id (SlitDomain C)).Homotopy (clampMap C a) where
  toFun p := ⟨horizontalValue a p.1.val p.2, horizontalValue_mem C a p.1.val p.1.property.1 p.2 p.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [horizontalValue, Complex.mk_eq_add_mul_I]
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [horizontalValue]
  map_one_left z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [horizontalValue, clampMap, clampValue]

def finalHomotopy (C : Set ℂ) (a : ℝ) (hBelow : ∀ c ∈ C, a < c.re) :
    (clampMap C a).Homotopy (ContinuousMap.const (SlitDomain C) ⟨(a : ℂ), basepoint_mem C a hBelow⟩) where
  toFun p := ⟨finalValue a p.1.val p.2, finalValue_mem C a p.1.val p.1.property.2 hBelow p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [finalValue, Complex.mk_eq_add_mul_I]
    fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [finalValue, clampMap, clampValue]
  map_one_left z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [finalValue]

/-- The explicit two-stage homotopy contracts the actual slit domain. -/
theorem slitDomain_contractible (C : Set ℂ) (a : ℝ) (hBelow : ∀ c ∈ C, a < c.re) :
    ContractibleSpace (SlitDomain C) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨(a : ℂ), basepoint_mem C a hBelow⟩, ?_⟩
  exact ⟨(horizontalHomotopy C a).trans (finalHomotopy C a hBelow)⟩

theorem exists_left_basepoint (C : Set ℂ) (hC : C.Finite) :
    ∃ a : ℝ, ∀ c ∈ C, a < c.re := by
  obtain ⟨L, hL⟩ := (hC.image Complex.re).bddBelow
  refine ⟨L - 1, ?_⟩
  intro c hc
  have hBound : L ≤ c.re := hL ⟨c, hc, rfl⟩
  linarith

theorem finite_slitDomain_contractible (C : Set ℂ) (hC : C.Finite) :
    ContractibleSpace (SlitDomain C) := by
  obtain ⟨a, ha⟩ := exists_left_basepoint C hC
  exact slitDomain_contractible C a ha

theorem slitPlane_subset_punctured (C : Set ℂ) : slitPlane C ⊆ Cᶜ := by
  intro z hz hC
  exact (lt_irrefl z.re) (hz z hC rfl)

theorem finite_slitPlane_open (C : Set ℂ) (hC : C.Finite) : IsOpen (slitPlane C) := by
  have hClosed (c : ℂ) : IsClosed {z : ℂ | z.im = c.im ∧ c.re ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hUnion := hC.isClosed_biUnion (fun c _ => hClosed c)
  have hEq : slitPlane C = (⋃ c ∈ C, {z : ℂ | z.im = c.im ∧ c.re ≤ z.re})ᶜ := by
    ext z
    simp only [slitPlane, mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists, not_and, not_le]
  rw [hEq]
  exact hUnion.isOpen_compl

theorem finite_slitDomain_simplyConnected (C : Set ℂ) (hC : C.Finite) :
    SimplyConnectedSpace (SlitDomain C) := by
  letI := finite_slitDomain_contractible C hC
  infer_instance

end NLASlitPlane

end

/-! Constructed actual analytic local power coordinates with exponent equal to polynomial root multiplicity. -/

noncomputable section

namespace NLALocalPowerNormalForm

open Filter Set Polynomial
open scoped Topology

def unitValueRoot (U : ℂ → ℂ) (w : ℂ) (e : ℕ) : ℂ := (U w) ^ ((e : ℂ)⁻¹)

def normalizedUnit (U : ℂ → ℂ) (w z : ℂ) : ℂ := U z / U w

/-- The principal root is used only for the unit normalized to one; the root
of its value at the base point is a constant choice. -/
def localPowerChart (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (z : ℂ) : ℂ :=
  (z - w) * unitValueRoot U w e * (normalizedUnit U w z) ^ ((e : ℂ)⁻¹)

theorem unitValueRoot_pow (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (he : e ≠ 0) :
    (unitValueRoot U w e) ^ e = U w := Complex.cpow_nat_inv_pow _ he

theorem unitValueRoot_ne_zero (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (he : e ≠ 0)
    (hu : U w ≠ 0) : unitValueRoot U w e ≠ 0 := by
  intro hz
  have hp := unitValueRoot_pow U w e he
  rw [hz, zero_pow he] at hp
  exact hu hp.symm

theorem normalizedUnit_self (U : ℂ → ℂ) (w : ℂ) (hu : U w ≠ 0) :
    normalizedUnit U w w = 1 := div_self hu

theorem localPowerChart_self (U : ℂ → ℂ) (w : ℂ) (e : ℕ) :
    localPowerChart U w e w = 0 := by simp only [localPowerChart, sub_self, zero_mul]

/-- This algebraic root identity is global. Analytic regularity of the chosen
root function is needed only near the normalized value one. -/
theorem localPowerChart_pow (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (he : e ≠ 0)
    (hu : U w ≠ 0) (z : ℂ) :
    (localPowerChart U w e z) ^ e = (z - w) ^ e * U z := by
  rw [localPowerChart, mul_pow, mul_pow, unitValueRoot_pow U w e he,
    Complex.cpow_nat_inv_pow _ he]
  dsimp [normalizedUnit]
  field_simp [hu]

theorem normalizedUnit_analyticAt (U : ℂ → ℂ) (w : ℂ) (hU : AnalyticAt ℂ U w)
    (hu : U w ≠ 0) : AnalyticAt ℂ (normalizedUnit U w) w :=
  hU.div analyticAt_const hu

theorem localPowerChart_analyticAt (U : ℂ → ℂ) (w : ℂ) (e : ℕ)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0) : AnalyticAt ℂ (localPowerChart U w e) w := by
  have hroot : AnalyticAt ℂ (fun z => (normalizedUnit U w z) ^ ((e : ℂ)⁻¹)) w :=
    (normalizedUnit_analyticAt U w hU hu).cpow analyticAt_const
      (by rw [normalizedUnit_self U w hu]; exact Complex.one_mem_slitPlane)
  exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul hroot

theorem localPowerChart_hasStrictDerivAt (U : ℂ → ℂ) (w : ℂ) (e : ℕ)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0) :
    HasStrictDerivAt (localPowerChart U w e) (unitValueRoot U w e) w := by
  have hNorm := hU.hasStrictDerivAt.div_const (U w)
  have hRoot := hNorm.cpow_const (c := (e : ℂ)⁻¹)
    (by rw [div_self hu]; exact Complex.one_mem_slitPlane)
  have hLinear : HasStrictDerivAt (fun z : ℂ => z - w) 1 w := (hasStrictDerivAt_id w).sub_const w
  have hScaled := HasStrictDerivAt.mul_const hLinear (unitValueRoot U w e)
  have hChart := HasStrictDerivAt.mul hScaled hRoot
  simpa [localPowerChart, normalizedUnit, hu] using! hChart

theorem localPowerChart_hasDerivAt (U : ℂ → ℂ) (w : ℂ) (e : ℕ)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0) :
    HasDerivAt (localPowerChart U w e) (unitValueRoot U w e) w :=
  (localPowerChart_hasStrictDerivAt U w e hU hu).hasDerivAt

theorem localPowerChart_deriv_ne_zero (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (he : e ≠ 0)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0) : deriv (localPowerChart U w e) w ≠ 0 := by
  rw [(localPowerChart_hasDerivAt U w e hU hu).deriv]
  exact unitValueRoot_ne_zero U w e he hu

/-- A genuine inverse-function-theorem chart, whose underlying function is the
explicit coordinate above. Its source is an actual neighborhood of w. -/
theorem localPowerChart_openPartialHomeomorph (U : ℂ → ℂ) (w : ℂ) (e : ℕ) (he : e ≠ 0)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0) :
    ∃ χ : OpenPartialHomeomorph ℂ ℂ,
      (χ : ℂ → ℂ) = localPowerChart U w e ∧ w ∈ χ.source := by
  let hD := localPowerChart_hasStrictDerivAt U w e hU hu
  let hF := hD.hasStrictFDerivAt_equiv (unitValueRoot_ne_zero U w e he hu)
  exact ⟨hF.toOpenPartialHomeomorph (localPowerChart U w e), rfl,
    hF.mem_toOpenPartialHomeomorph_source⟩

/-- Source-facing analytic normal form. The coordinate is a genuine local
homeomorphism and the power identity holds throughout an actual open
neighborhood on which the coordinate is analytic. -/
theorem exists_local_power_normal_form (F U : ℂ → ℂ) (w t : ℂ) (e : ℕ) (he : 1 ≤ e)
    (hU : AnalyticAt ℂ U w) (hu : U w ≠ 0)
    (hFactor : ∀ᶠ z in 𝓝 w, F z - t = (z - w) ^ e * U z) :
    ∃ (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ),
      IsOpen V ∧ w ∈ V ∧ V ⊆ χ.source ∧ χ w = 0 ∧ AnalyticOnNhd ℂ χ V ∧
      deriv χ w ≠ 0 ∧ ∀ z ∈ V, (χ z) ^ e = F z - t := by
  have he0 : e ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp he)
  obtain ⟨χ, hχ, hwχ⟩ := localPowerChart_openPartialHomeomorph U w e he0 hU hu
  have hA : AnalyticAt ℂ χ w := by
    rw [hχ]
    exact localPowerChart_analyticAt U w e hU hu
  have hD : deriv χ w ≠ 0 := by
    rw [hχ]
    exact localPowerChart_deriv_ne_zero U w e he0 hU hu
  have hPow : ∀ᶠ z in 𝓝 w, (χ z) ^ e = F z - t := by
    filter_upwards [hFactor] with z hz
    rw [hχ, localPowerChart_pow U w e he0 hu]
    exact hz.symm
  have hAll : ∀ᶠ z in 𝓝 w,
      z ∈ χ.source ∧ AnalyticAt ℂ χ z ∧ (χ z) ^ e = F z - t := by
    filter_upwards [χ.open_source.mem_nhds hwχ, hA.eventually_analyticAt, hPow] with z hz hza hzp
    exact ⟨hz, hza, hzp⟩
  obtain ⟨V, hVsub, hVopen, hwV⟩ := eventually_nhds_iff.mp hAll
  refine ⟨χ, V, hVopen, hwV, (fun z hz => (hVsub z hz).1), ?_,
    (fun z hz => (hVsub z hz).2.1), hD, (fun z hz => (hVsub z hz).2.2)⟩
  rw [hχ, localPowerChart_self]

theorem polynomial_eval_analyticAt (p : Polynomial ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun z => p.eval z) w :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) w (by trivial)

/-- The unit factor is constructed from the actual polynomial multiplicity
factorization; denominator nonvanishing is used on an actual neighborhood. -/
theorem polynomial_quotient_unit_factor (f q : Polynomial ℂ) (t w : ℂ)
    (hP : f - Polynomial.C t * q ≠ 0) (hq : q.eval w ≠ 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U w ∧ U w ≠ 0 ∧
      ∀ᶠ z in 𝓝 w, f.eval z / q.eval z - t =
        (z - w) ^ ((f - Polynomial.C t * q).rootMultiplicity w) * U z := by
  let P := f - Polynomial.C t * q
  obtain ⟨H, hFactor, hNot⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP w
  have hH : H.eval w ≠ 0 := by
    intro hz
    exact hNot (Polynomial.dvd_iff_isRoot.mpr hz)
  let U := fun z => H.eval z / q.eval z
  have hU : AnalyticAt ℂ U w := (polynomial_eval_analyticAt H w).div (polynomial_eval_analyticAt q w) hq
  refine ⟨U, hU, div_ne_zero hH hq, ?_⟩
  have hqNear : ∀ᶠ z in 𝓝 w, q.eval z ≠ 0 :=
    (polynomial_eval_analyticAt q w).continuousAt.eventually (eventually_ne_nhds hq)
  filter_upwards [hqNear] with z hz
  have heval := congrArg (fun p : Polynomial ℂ => p.eval z) hFactor
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at heval
  change f.eval z / q.eval z - t = (z - w) ^ P.rootMultiplicity w * (H.eval z / q.eval z)
  have hquot : f.eval z / q.eval z - t = P.eval z / q.eval z := by
    dsimp [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hz]
  rw [hquot, heval, mul_div_assoc]

/-- An actual local z^e normal form for the rational pencil, with e its actual
finite root multiplicity. No selected chart or local degree is assumed. -/
theorem polynomial_quotient_local_power_normal_form (f q : Polynomial ℂ) (t w : ℂ)
    (hP : f - Polynomial.C t * q ≠ 0)
    (hRoot : (f - Polynomial.C t * q).eval w = 0) (hq : q.eval w ≠ 0) :
    1 ≤ (f - Polynomial.C t * q).rootMultiplicity w ∧
    ∃ (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ),
      IsOpen V ∧ w ∈ V ∧ V ⊆ χ.source ∧ (∀ z ∈ V, q.eval z ≠ 0) ∧
      χ w = 0 ∧ AnalyticOnNhd ℂ χ V ∧
      deriv χ w ≠ 0 ∧ ∀ z ∈ V,
        (χ z) ^ ((f - Polynomial.C t * q).rootMultiplicity w) = f.eval z / q.eval z - t := by
  have he : 1 ≤ (f - Polynomial.C t * q).rootMultiplicity w :=
    Nat.succ_le_iff.mpr ((Polynomial.rootMultiplicity_pos hP).mpr hRoot)
  obtain ⟨U, hU, hu, hFactor⟩ := polynomial_quotient_unit_factor f q t w hP hq
  obtain ⟨χ, V, hVo, hwV, hVs, hχ0, hAnal, hD, hEq⟩ :=
    exists_local_power_normal_form (fun z => f.eval z / q.eval z) U w t _ he hU hu hFactor
  have hqOpen : IsOpen {z : ℂ | q.eval z ≠ 0} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (polynomial_eval_analyticAt q z).continuousAt.eventually (eventually_ne_nhds hz)
  exact ⟨he, χ, V ∩ {z : ℂ | q.eval z ≠ 0}, hVo.inter hqOpen, ⟨hwV, hq⟩,
    (fun z hz => hVs hz.1), (fun z hz => hz.2), hχ0,
    (fun z hz => hAnal z hz.1), hD, (fun z hz => hEq z hz.1)⟩

end NLALocalPowerNormalForm

end

/-! Actual invertible plane shear separating finitely many puncture heights and a basepoint. -/

noncomputable section

namespace NLAGenericPlaneCoordinates

open Set

def shear (t : ℝ) (z : ℂ) : ℂ := ⟨z.re, z.im + t * z.re⟩

theorem shear_neg_left (t : ℝ) (z : ℂ) : shear (-t) (shear t z) = z := by
  apply Complex.ext <;> simp [shear]

theorem shear_neg_right (t : ℝ) (z : ℂ) : shear t (shear (-t) z) = z := by
  apply Complex.ext <;> simp [shear]

theorem shear_continuous (t : ℝ) : Continuous (shear t) := by
  unfold shear
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

def shearHomeomorph (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := shear t
  invFun := shear (-t)
  left_inv := shear_neg_left t
  right_inv := shear_neg_right t
  continuous_toFun := shear_continuous t
  continuous_invFun := shear_continuous (-t)

theorem shear_zero (t : ℝ) : shear t 0 = 0 := by
  apply Complex.ext <;> simp [shear]

theorem finite_heights_separable (C : Set ℂ) (hC : C.Finite) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Set.InjOn (fun z : ℂ => (shear t z).im) C := by
  let bad : Set ℝ := (fun w : ℂ × ℂ => -(w.1.im - w.2.im) / (w.1.re - w.2.re)) '' (C ×ˢ C)
  have hBad : bad.Finite := (hC.prod hC).image _
  have hDense : Dense badᶜ := hBad.countable.dense_compl ℝ
  obtain ⟨t, ht, hNot⟩ := hDense.inter_open_nonempty (Ioo 0 1) isOpen_Ioo (by simp)
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro c hc d hd hImaginary
  change c.im + t * c.re = d.im + t * d.re at hImaginary
  by_cases hRe : c.re = d.re
  · apply Complex.ext hRe
    rw [hRe] at hImaginary
    linarith
  · exfalso
    apply hNot
    have hDen : c.re - d.re ≠ 0 := sub_ne_zero.mpr hRe
    have hSlope : t = -(c.im - d.im) / (c.re - d.re) := by
      apply (eq_div_iff hDen).mpr
      nlinarith
    exact ⟨(c, d), ⟨hc, hd⟩, hSlope.symm⟩

theorem finite_heights_separable_with_basepoint (C : Set ℂ) (hC : C.Finite) (b : ℂ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      Set.InjOn (fun z : ℂ => (shearHomeomorph t z).im) (insert b C) := by
  exact finite_heights_separable (insert b C) (hC.insert b)

end NLAGenericPlaneCoordinates

end

/-! Constructed finite open-cover subdivision and exact actual path-word homotopy equality. -/

noncomputable section

namespace NLAPathSubdivision

open Set unitInterval

def intervalSegment (a b : unitInterval) : Path a b where
  toFun s := ⟨(1 - s.val) * a.val + s.val * b.val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · have hA := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr a.property.2)
      have hB := mul_nonneg s.property.1 (sub_nonneg.mpr b.property.2)
      nlinarith⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

theorem intervalSegment_mem_Icc (a b s : unitInterval) (hab : a ≤ b) :
    intervalSegment a b s ∈ Icc a b := by
  constructor
  · change a.val ≤ (1 - s.val) * a.val + s.val * b.val
    have h := mul_nonneg s.property.1 (sub_nonneg.mpr hab)
    nlinarith
  · change (1 - s.val) * a.val + s.val * b.val ≤ b.val
    have h := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hab)
    nlinarith

def parameterWord (t : ℕ → unitInterval) : (n : ℕ) → Path.Homotopic.Quotient (t 0) (t n)
  | 0 => Path.Homotopic.Quotient.refl (t 0)
  | n + 1 => (parameterWord t n).trans (Path.Homotopic.Quotient.mk (intervalSegment (t n) (t (n + 1))))

theorem parameterWord_eq_segment (t : ℕ → unitInterval) (n : ℕ) :
    parameterWord t n = Path.Homotopic.Quotient.mk (intervalSegment (t 0) (t n)) := by
  letI : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact Subsingleton.elim _ _

theorem pathClass_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c)
    (f : C(X, Y)) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  refine Quotient.inductionOn₂ p q (fun α β => ?_)
  change Path.Homotopic.Quotient.mk ((α.trans β).map f.continuous) =
    Path.Homotopic.Quotient.mk ((α.map f.continuous).trans (β.map f.continuous))
  rw [Path.map_trans]

def mappedWord {X : Type*} [TopologicalSpace X] (γ : C(unitInterval, X))
    (t : ℕ → unitInterval) : (n : ℕ) → Path.Homotopic.Quotient (γ (t 0)) (γ (t n))
  | 0 => Path.Homotopic.Quotient.refl (γ (t 0))
  | n + 1 => (mappedWord γ t n).trans
      (Path.Homotopic.Quotient.mk ((intervalSegment (t n) (t (n + 1))).map γ.continuous))

theorem mappedWord_eq_parameterWord_map {X : Type*} [TopologicalSpace X]
    (γ : C(unitInterval, X)) (t : ℕ → unitInterval) (n : ℕ) :
    mappedWord γ t n = (parameterWord t n).map γ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mappedWord, parameterWord, pathClass_map_trans, ih,
      Path.Homotopic.Quotient.mk_map]

/-- This is an equality of the actual path class with a finite concatenation
of actual subpaths, rather than an assumed decomposition into generators. -/
theorem mappedWord_eq_path {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (t : ℕ → unitInterval) (n : ℕ) (h0 : t 0 = 0) (hn : t n = 1) :
    (mappedWord γ.toContinuousMap t n).cast
      (by rw [h0]; exact γ.source.symm) (by rw [hn]; exact γ.target.symm) =
        Path.Homotopic.Quotient.mk γ := by
  rw [mappedWord_eq_parameterWord_map, parameterWord_eq_segment]
  change Path.Homotopic.Quotient.mk (((intervalSegment (t 0) (t n)).map γ.continuous).cast _ _) = _
  congr 1
  ext s
  simp [intervalSegment, Path.map, h0, hn]
  rfl

/-- The partition and all local arcs are constructed from the actual open
cover of the path image. No local generator or loop-generation premise is used. -/
theorem exists_actual_subpath_cover {X ι : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i))
    (hCover : Set.range γ ⊆ ⋃ i, U i) :
    ∃ (t : ℕ → unitInterval) (n : ℕ) (h0 : t 0 = 0) (hn : t n = 1), 1 ≤ n ∧ Monotone t ∧
      (∀ j < n, ∃ i, Set.range ((intervalSegment (t j) (t (j + 1))).map γ.continuous) ⊆ U i) ∧
      (mappedWord γ.toContinuousMap t n).cast
        (by rw [h0]; exact γ.source.symm)
        (by rw [hn]; exact γ.target.symm) =
          Path.Homotopic.Quotient.mk γ := by
  obtain ⟨t, ht0, hMono, ⟨N, hN⟩, hIntervals⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hOpen i).preimage γ.continuous) (by
        intro s _
        simpa only [Set.mem_iUnion, Set.mem_preimage] using hCover ⟨s, rfl⟩)
  let n := N + 1
  have htn : t n = 1 := hN n (by omega)
  refine ⟨t, n, ht0, htn, by omega, hMono, ?_, ?_⟩
  · intro j _
    obtain ⟨i, hi⟩ := hIntervals j
    refine ⟨i, ?_⟩
    rintro z ⟨s, rfl⟩
    exact hi (intervalSegment_mem_Icc _ _ s (hMono (Nat.le_succ j)))
  · exact mappedWord_eq_path γ t n ht0 htn

end NLAPathSubdivision

end

/-! Derived positive strip width, actual punctured-plane cover and two contractible overlap sides. -/

noncomputable section

namespace NLASlitStripCover

open Set NLASlitPlane

def strip (c : ℂ) (ε : ℝ) : Set ℂ :=
  {z | c.re < z.re ∧ c.im - ε < z.im ∧ z.im < c.im + ε}

def lowerSide (c : ℂ) (ε : ℝ) : Set ℂ :=
  {z | c.re < z.re ∧ c.im - ε < z.im ∧ z.im < c.im}

def upperSide (c : ℂ) (ε : ℝ) : Set ℂ :=
  {z | c.re < z.re ∧ c.im < z.im ∧ z.im < c.im + ε}

def heightsSeparated (C : Set ℂ) (ε : ℝ) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 2 * ε < |c.im - d.im|

theorem strip_open (c : ℂ) (ε : ℝ) : IsOpen (strip c ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem strip_convex (c : ℂ) (ε : ℝ) : Convex ℝ (strip c ε) := by
  exact ((convex_Ioi c.re).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo (c.im - ε) (c.im + ε)).linear_preimage Complex.imCLM.toLinearMap)

theorem lowerSide_convex (c : ℂ) (ε : ℝ) : Convex ℝ (lowerSide c ε) := by
  exact ((convex_Ioi c.re).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo (c.im - ε) c.im).linear_preimage Complex.imCLM.toLinearMap)

theorem upperSide_convex (c : ℂ) (ε : ℝ) : Convex ℝ (upperSide c ε) := by
  exact ((convex_Ioi c.re).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo c.im (c.im + ε)).linear_preimage Complex.imCLM.toLinearMap)

theorem strip_pairwise_disjoint (C : Set ℂ) (ε : ℝ) (hSep : heightsSeparated C ε)
    (c d : ℂ) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) :
    Disjoint (strip c ε) (strip d ε) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  rcases hz with ⟨_, hzLo, hzHi⟩
  rcases hw with ⟨_, hwLo, hwHi⟩
  have hClose : |c.im - d.im| < 2 * ε := by
    apply abs_lt.mpr
    constructor <;> linarith
  exact (not_lt_of_ge (hSep c hc d hd hcd).le) hClose

theorem strip_mem_slit_iff (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (c : ℂ) (hc : c ∈ C) (z : ℂ) (hz : z ∈ strip c ε) :
    z ∈ slitPlane C ↔ z.im ≠ c.im := by
  rcases hz with ⟨hRe, hLo, hHi⟩
  constructor
  · intro hMem hEqual
    exact (not_lt_of_ge hRe.le) (hMem c hc hEqual)
  · intro hNonzero d hd hEqual
    by_cases hdc : d = c
    · exact False.elim (hNonzero (hEqual.trans (congrArg Complex.im hdc)))
    · have hGap := hSep c hc d hd (Ne.symm hdc)
      have hClose : |c.im - d.im| < ε := by
        apply abs_lt.mpr
        rw [hEqual] at hLo hHi
        constructor <;> linarith
      exfalso
      linarith

theorem strip_excludes_punctures (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (c : ℂ) (hc : c ∈ C) : strip c ε ⊆ Cᶜ := by
  intro z hz hzC
  by_cases hzc : z = c
  · have hRe := hz.1
    subst z
    exact (lt_irrefl c.re) hRe
  · have hGap := hSep c hc z hzC (Ne.symm hzc)
    have hClose : |c.im - z.im| < ε := by
      apply abs_lt.mpr
      constructor <;> linarith [hz.2.1, hz.2.2]
    linarith

theorem slit_strip_cover (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) :
    Cᶜ = slitPlane C ∪ ⋃ c ∈ C, strip c ε := by
  classical
  apply Set.Subset.antisymm
  · intro z hz
    by_cases hSlit : z ∈ slitPlane C
    · exact Or.inl hSlit
    · right
      simp only [slitPlane, Set.mem_ofPred_eq, not_forall, not_lt] at hSlit
      obtain ⟨c, hc, hImaginary, hReal⟩ := hSlit
      have hStrict : c.re < z.re := by
        apply lt_of_le_of_ne hReal
        intro he
        have hzc : z = c := Complex.ext he.symm hImaginary
        exact hz (hzc.symm ▸ hc)
      exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hStrict, by rw [hImaginary]; constructor <;> linarith⟩⟩
  · intro z hz
    rcases hz with hz | hz
    · exact slitPlane_subset_punctured C hz
    · obtain ⟨c, hUnion⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hc, hStrip⟩ := Set.mem_iUnion.mp hUnion
      exact strip_excludes_punctures C ε hε hSep c hc hStrip

theorem slit_strip_intersection (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (c : ℂ) (hc : c ∈ C) :
    slitPlane C ∩ strip c ε = lowerSide c ε ∪ upperSide c ε := by
  ext z
  constructor
  · rintro ⟨hSlit, hStrip⟩
    have hNe := (strip_mem_slit_iff C ε hε hSep c hc z hStrip).mp hSlit
    rcases lt_or_gt_of_ne hNe with h | h
    · exact Or.inl ⟨hStrip.1, hStrip.2.1, h⟩
    · exact Or.inr ⟨hStrip.1, h, hStrip.2.2⟩
  · intro hz
    have hStrip : z ∈ strip c ε := by
      rcases hz with hz | hz
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    refine ⟨(strip_mem_slit_iff C ε hε hSep c hc z hStrip).mpr ?_, hStrip⟩
    rcases hz with hz | hz
    · exact ne_of_lt hz.2.2
    · exact ne_of_gt hz.2.1

theorem lowerSide_open (c : ℂ) (ε : ℝ) : IsOpen (lowerSide c ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem upperSide_open (c : ℂ) (ε : ℝ) : IsOpen (upperSide c ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem lowerSide_nonempty (c : ℂ) (ε : ℝ) (hε : 0 < ε) : (lowerSide c ε).Nonempty := by
  refine ⟨⟨c.re + 1, c.im - ε / 2⟩, ?_⟩
  dsimp [lowerSide]
  constructor
  · linarith
  · constructor <;> linarith

theorem upperSide_nonempty (c : ℂ) (ε : ℝ) (hε : 0 < ε) : (upperSide c ε).Nonempty := by
  refine ⟨⟨c.re + 1, c.im + ε / 2⟩, ?_⟩
  dsimp [upperSide]
  constructor
  · linarith
  · constructor <;> linarith

theorem lowerSide_contractible (c : ℂ) (ε : ℝ) (hε : 0 < ε) : ContractibleSpace (lowerSide c ε) :=
  (lowerSide_convex c ε).contractibleSpace (lowerSide_nonempty c ε hε)

theorem upperSide_contractible (c : ℂ) (ε : ℝ) (hε : 0 < ε) : ContractibleSpace (upperSide c ε) :=
  (upperSide_convex c ε).contractibleSpace (upperSide_nonempty c ε hε)

theorem strip_contractible (c : ℂ) (ε : ℝ) (hε : 0 < ε) : ContractibleSpace (strip c ε) := by
  apply (strip_convex c ε).contractibleSpace
  obtain ⟨z, hz⟩ := lowerSide_nonempty c ε hε
  exact ⟨z, hz.1, hz.2.1, by linarith [hz.2.2]⟩

/-- A uniform positive strip width is derived from the actual finite puncture
set and distinct heights, rather than supplied as a separation oracle. -/
theorem exists_separated_width (C : Set ℂ) (hC : C.Finite) (hHeights : Set.InjOn Complex.im C) :
    ∃ ε : ℝ, 0 < ε ∧ heightsSeparated C ε := by
  let recips : Set ℝ := (fun w : ℂ × ℂ => 1 / |w.1.im - w.2.im|) '' (C ×ˢ C)
  have hFinite : recips.Finite := (hC.prod hC).image _
  obtain ⟨B, hB⟩ := hFinite.bddAbove
  let K := max B 0 + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_right B 0]
  refine ⟨1 / (4 * K), by positivity, ?_⟩
  intro c hc d hd hcd
  have hNe : c.im ≠ d.im := fun he => hcd (hHeights hc hd he)
  have hGap : 0 < |c.im - d.im| := abs_pos.mpr (sub_ne_zero.mpr hNe)
  have hRecip : 1 / |c.im - d.im| ≤ B := hB ⟨(c, d), ⟨hc, hd⟩, rfl⟩
  have hRecipK : 1 / |c.im - d.im| < K := by
    dsimp [K]
    linarith [le_max_left B 0]
  have hProduct : 1 < K * |c.im - d.im| := (div_lt_iff₀ hGap).mp hRecipK
  rw [mul_one_div]
  apply (div_lt_iff₀ (by positivity : 0 < 4 * K)).mpr
  nlinarith

end NLASlitStripCover

end

/-! Constructed projection-preserving product homeomorphism for simply connected covering bases. -/

noncomputable section

namespace NLASlitCoverTrivialisation

open Set Function Topology
open NLAProperRationalMap NLARationalCover NLASlitPlane

section Generic

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable {f : E → X} (hf : IsCoveringMap f) (x₀ : X)

def coveringSection (e : f ⁻¹' {x₀}) : C(X, E) :=
  (hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ e.val e.property).choose

theorem coveringSection_start (e : f ⁻¹' {x₀}) : coveringSection hf x₀ e x₀ = e.val :=
  (hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ e.val e.property).choose_spec.1.1

theorem coveringSection_lifts (e : f ⁻¹' {x₀}) : f ∘ coveringSection hf x₀ e = id :=
  (hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ e.val e.property).choose_spec.1.2

theorem coveringSection_rightInverse (e : f ⁻¹' {x₀}) (x : X) :
    f (coveringSection hf x₀ e x) = x := congrFun (coveringSection_lifts hf x₀ e) x

theorem coveringSection_isOpenEmbedding (e : f ⁻¹' {x₀}) :
    Topology.IsOpenEmbedding (coveringSection hf x₀ e) := by
  apply hf.isLocalHomeomorph.isOpenEmbedding_of_comp
  · rw [coveringSection_lifts]
    exact Topology.IsOpenEmbedding.id
  · exact (coveringSection hf x₀ e).continuous

def coveringProductMap (z : (f ⁻¹' {x₀}) × X) : E := coveringSection hf x₀ z.1 z.2

theorem coveringProductMap_continuous : Continuous (coveringProductMap hf x₀) := by
  letI := (hf x₀).discreteTopology_fiber
  exact continuous_prod_of_discrete_left.mpr (fun e => (coveringSection hf x₀ e).continuous)

theorem coveringProductMap_isOpenMap : IsOpenMap (coveringProductMap hf x₀) := by
  letI := (hf x₀).discreteTopology_fiber
  exact isOpenMap_prod_of_discrete_left.mpr (fun e => (coveringSection_isOpenEmbedding hf x₀ e).isOpenMap)

theorem coveringProductMap_injective : Injective (coveringProductMap hf x₀) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have hxy : x = y := by
    simpa only [coveringProductMap, coveringSection_rightInverse] using congrArg f h
  subst y
  have hcomp : f ∘ coveringSection hf x₀ a = f ∘ coveringSection hf x₀ b := by
    rw [coveringSection_lifts, coveringSection_lifts]
  have hsec := hf.eq_of_comp_eq (coveringSection hf x₀ a).continuous
    (coveringSection hf x₀ b).continuous hcomp x h
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  calc
    a.val = coveringSection hf x₀ a x₀ := (coveringSection_start hf x₀ a).symm
    _ = coveringSection hf x₀ b x₀ := congrFun hsec x₀
    _ = b.val := coveringSection_start hf x₀ b

theorem coveringProductMap_surjective : Surjective (coveringProductMap hf x₀) := by
  intro e
  let g : C(X, E) := coveringSection hf (f e) ⟨e, rfl⟩
  have hg : f ∘ g = id := coveringSection_lifts hf (f e) ⟨e, rfl⟩
  let a : f ⁻¹' {x₀} := ⟨g x₀, congrFun hg x₀⟩
  have hcomp : f ∘ coveringSection hf x₀ a = f ∘ g := by rw [coveringSection_lifts, hg]
  have hsec := hf.eq_of_comp_eq (coveringSection hf x₀ a).continuous g.continuous hcomp x₀
    (coveringSection_start hf x₀ a)
  refine ⟨(a, f e), ?_⟩
  change coveringSection hf x₀ a (f e) = e
  rw [congrFun hsec (f e)]
  exact coveringSection_start hf (f e) ⟨e, rfl⟩

def coveringProductHomeomorph : ((f ⁻¹' {x₀}) × X) ≃ₜ E :=
  (Equiv.ofBijective (coveringProductMap hf x₀)
    ⟨coveringProductMap_injective hf x₀, coveringProductMap_surjective hf x₀⟩).toHomeomorphOfContinuousOpen
      (coveringProductMap_continuous hf x₀) (coveringProductMap_isOpenMap hf x₀)

theorem coveringProductHomeomorph_projects (z : (f ⁻¹' {x₀}) × X) :
    f (coveringProductHomeomorph hf x₀ z) = z.2 := coveringSection_rightInverse hf x₀ z.1 z.2

end Generic

def rationalSlitMap (p q : Polynomial ℂ) :=
  (slitPlane (criticalValues p q)).restrictPreimage (rationalMap p q)

theorem rationalSlitMap_isCoveringMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    IsCoveringMap (rationalSlitMap p q) :=
  ((rationalMap_coveringOn_regularValues p q hq hdeg hcop).mono
    (slitPlane_subset_punctured _)).isCoveringMap_restrictPreimage

theorem rationalSlitDomain_simplyConnected (p q : Polynomial ℂ) :
    SimplyConnectedSpace (SlitDomain (criticalValues p q)) :=
  finite_slitDomain_simplyConnected _ (criticalValues_finite p q)

theorem rationalSlitDomain_locallyPathConnected (p q : Polynomial ℂ) :
    LocallyPathConnectedSpace (SlitDomain (criticalValues p q)) := by
  letI : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)
  exact (finite_slitPlane_open _ (criticalValues_finite p q)).locallyPathConnectedSpace

def rationalSlitProductHomeomorph (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (x₀ : SlitDomain (criticalValues p q)) :
    ((rationalSlitMap p q ⁻¹' {x₀}) × SlitDomain (criticalValues p q)) ≃ₜ
      (rationalMap p q ⁻¹' slitPlane (criticalValues p q)) := by
  letI := rationalSlitDomain_simplyConnected p q
  letI := rationalSlitDomain_locallyPathConnected p q
  exact coveringProductHomeomorph (rationalSlitMap_isCoveringMap p q hq hdeg hcop) x₀

theorem rationalSlitProductHomeomorph_projects (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (x₀ : SlitDomain (criticalValues p q))
    (z : (rationalSlitMap p q ⁻¹' {x₀}) × SlitDomain (criticalValues p q)) :
    rationalSlitMap p q (rationalSlitProductHomeomorph p q hq hdeg hcop x₀ z) = z.2 := by
  letI := rationalSlitDomain_simplyConnected p q
  letI := rationalSlitDomain_locallyPathConnected p q
  exact coveringProductHomeomorph_projects (rationalSlitMap_isCoveringMap p q hq hdeg hcop) x₀ z

end NLASlitCoverTrivialisation

end

/-! Explicit disk-to-plane transport and actual component-cover slit trivialisation. -/

noncomputable section

namespace NLADiskSlitTransport

open Set Function Topology
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy
open NLASlitPlane NLASlitCoverTrivialisation

def planeBallHomeomorph (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ Metric.ball (0 : ℂ) r :=
  ((Homeomorph.Set.univ ℂ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) (0 : ℂ) r).symm)).trans
      ((OpenPartialHomeomorph.univBall (E := ℂ) (0 : ℂ) r).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) hr)))

def diskCriticalSet (p q : Polynomial ℂ) (r : ℝ) : Set (Metric.ball (0 : ℂ) r) :=
  Subtype.val ⁻¹' criticalValues p q

theorem diskCriticalSet_finite (p q : Polynomial ℂ) (r : ℝ) : (diskCriticalSet p q r).Finite :=
  (criticalValues_finite p q).preimage Subtype.coe_injective.injOn

def transportedCriticalValues (p q : Polynomial ℂ) (r : ℝ)
    (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) : Set ℂ := τ '' diskCriticalSet p q r

theorem transportedCriticalValues_finite (p q : Polynomial ℂ) (r : ℝ)
    (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) : (transportedCriticalValues p q r τ).Finite :=
  (diskCriticalSet_finite p q r).image τ

def regularBaseHomeomorph (p q : Polynomial ℂ) (r : ℝ)
    (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) :
    diskRegularValues p q r ≃ₜ ((transportedCriticalValues p q r τ)ᶜ : Set ℂ) where
  toFun x := ⟨τ ⟨x.val, x.property.1⟩, by
    rintro ⟨y, hy, he⟩
    have hxy : y = ⟨x.val, x.property.1⟩ := τ.injective he
    have hcrit : (⟨x.val, x.property.1⟩ : Metric.ball (0 : ℂ) r) ∈ diskCriticalSet p q r := hxy ▸ hy
    exact x.property.2 hcrit⟩
  invFun z :=
    let w := τ.symm z.val
    ⟨w.val, w.property, by
      intro hcrit
      exact z.property ⟨w, hcrit, τ.apply_symm_apply z.val⟩⟩
  left_inv x := by
    apply Subtype.ext
    change (τ.symm (τ ⟨x.val, x.property.1⟩)).val = x.val
    exact congrArg (fun w : Metric.ball (0 : ℂ) r => w.val) (τ.symm_apply_apply ⟨x.val, x.property.1⟩)
  right_inv z := by
    apply Subtype.ext
    exact τ.apply_symm_apply z.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact τ.continuous.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (τ.symm.continuous.comp continuous_subtype_val)

def transportedComponentMap (p q : Polynomial ℂ) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ)
    (z : componentRegularSet p q r z₀) : ℂ :=
  regularBaseHomeomorph p q r τ (componentRegularMap p q r z₀ z)

theorem transportedComponentMap_coveringOn (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) :
    IsCoveringMapOn (transportedComponentMap p q r z₀ τ) (transportedCriticalValues p q r τ)ᶜ := by
  have hf := (componentRegularMap_isCoveringMap p q hq hdeg hcop r z₀).homeomorph_comp
    (regularBaseHomeomorph p q r τ)
  intro x hx
  exact ((hf ⟨x, hx⟩).subtypeVal_comp _
    (transportedCriticalValues_finite p q r τ).isClosed.isOpen_compl).to_isEvenlyCovered_preimage

def transportedComponentSlitMap (p q : Polynomial ℂ) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) :=
  (slitPlane (transportedCriticalValues p q r τ)).restrictPreimage (transportedComponentMap p q r z₀ τ)

theorem transportedComponentSlitMap_isCoveringMap (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ) :
    IsCoveringMap (transportedComponentSlitMap p q r z₀ τ) :=
  ((transportedComponentMap_coveringOn p q hq hdeg hcop r z₀ τ).mono
    (slitPlane_subset_punctured _)).isCoveringMap_restrictPreimage

def componentSlitProductHomeomorph (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ)
    (x₀ : SlitDomain (transportedCriticalValues p q r τ)) :
    ((transportedComponentSlitMap p q r z₀ τ ⁻¹' {x₀}) ×
      SlitDomain (transportedCriticalValues p q r τ)) ≃ₜ
      (transportedComponentMap p q r z₀ τ ⁻¹' slitPlane (transportedCriticalValues p q r τ)) := by
  letI := finite_slitDomain_simplyConnected _ (transportedCriticalValues_finite p q r τ)
  letI : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)
  letI := (finite_slitPlane_open _ (transportedCriticalValues_finite p q r τ)).locallyPathConnectedSpace
  exact coveringProductHomeomorph (transportedComponentSlitMap_isCoveringMap p q hq hdeg hcop r z₀ τ) x₀

theorem componentSlitProductHomeomorph_projects (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ)
    (z₀ : diskPreimage p q r) (τ : Metric.ball (0 : ℂ) r ≃ₜ ℂ)
    (x₀ : SlitDomain (transportedCriticalValues p q r τ))
    (z : (transportedComponentSlitMap p q r z₀ τ ⁻¹' {x₀}) ×
      SlitDomain (transportedCriticalValues p q r τ)) :
    transportedComponentSlitMap p q r z₀ τ
      (componentSlitProductHomeomorph p q hq hdeg hcop r z₀ τ x₀ z) = z.2 := by
  letI := finite_slitDomain_simplyConnected _ (transportedCriticalValues_finite p q r τ)
  letI : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)
  letI := (finite_slitPlane_open _ (transportedCriticalValues_finite p q r τ)).locallyPathConnectedSpace
  exact coveringProductHomeomorph_projects
    (transportedComponentSlitMap_isCoveringMap p q hq hdeg hcop r z₀ τ) x₀ z

end NLADiskSlitTransport

end

/-! Explicit actual power-map loop lifts, monodromy cycle and exact ramification cycle cost. -/

noncomputable section

namespace NLAPowerMapMonodromy

open Set Filter Topology

abbrev NonzeroComplex := {z : ℂ // z ≠ 0}

def puncturedOne : NonzeroComplex := ⟨1, one_ne_zero⟩

def powerMap (n : ℕ) (z : NonzeroComplex) : NonzeroComplex :=
  ⟨z.val ^ n, pow_ne_zero n z.property⟩

abbrev PowerFiber (n : ℕ) := powerMap n ⁻¹' {puncturedOne}

theorem powerMap_isCoveringMap (n : ℕ) (hn : n ≠ 0) : IsCoveringMap (powerMap n) :=
  isCoveringMap_npow n (Nat.cast_ne_zero.mpr hn)

theorem powerFiber_pow (n : ℕ) (a : PowerFiber n) : a.val.val ^ n = 1 :=
  congrArg Subtype.val a.property

def turn (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * (t : ℂ)

def unitCircleLoop : Path puncturedOne puncturedOne where
  toFun t := ⟨Complex.exp (turn t.val), Complex.exp_ne_zero _⟩
  continuous_toFun := by dsimp [turn]; fun_prop
  source' := by apply Subtype.ext; simp [turn, puncturedOne]
  target' := by apply Subtype.ext; simp [turn, puncturedOne, Complex.exp_two_pi_mul_I]

def unitCircleClass : FundamentalGroup NonzeroComplex puncturedOne :=
  FundamentalGroup.fromPath (.mk unitCircleLoop)

def rootPhase (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

theorem rootPhase_ne_zero (n : ℕ) : rootPhase n ≠ 0 := Complex.exp_ne_zero _

theorem rootPhase_primitive (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (rootPhase n) n :=
  Complex.isPrimitiveRoot_exp n hn

def rootLift (n : ℕ) (a : PowerFiber n) : C(unitInterval, NonzeroComplex) where
  toFun t := ⟨a.val.val * Complex.exp (turn t.val / (n : ℂ)),
    mul_ne_zero a.val.property (Complex.exp_ne_zero _)⟩
  continuous_toFun := by dsimp [turn]; fun_prop

theorem rootLift_zero (n : ℕ) (a : PowerFiber n) : rootLift n a 0 = a.val := by
  apply Subtype.ext
  simp [rootLift, turn]

theorem rootLift_one (n : ℕ) (a : PowerFiber n) :
    (rootLift n a 1).val = a.val.val * rootPhase n := by
  simp [rootLift, rootPhase, turn]

theorem rootLift_lifts (n : ℕ) (hn : n ≠ 0) (a : PowerFiber n) :
    powerMap n ∘ rootLift n a = unitCircleLoop := by
  funext t
  apply Subtype.ext
  change (a.val.val * Complex.exp (turn t.val / (n : ℂ))) ^ n = Complex.exp (turn t.val)
  rw [mul_pow, powerFiber_pow n a, one_mul, ← Complex.exp_nat_mul]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hn]

def powerMonodromy (n : ℕ) (hn : n ≠ 0) : Equiv.Perm (PowerFiber n) :=
  (powerMap_isCoveringMap n hn).monodromyPerm puncturedOne unitCircleClass

/-- The action is computed for the actual covering monodromy, using uniqueness
of the explicit continuous lift, rather than defining an unrelated rotation. -/
theorem powerMonodromy_apply (n : ℕ) (hn : n ≠ 0) (a : PowerFiber n) :
    (powerMonodromy n hn a).val.val = a.val.val * rootPhase n := by
  have h := (powerMap_isCoveringMap n hn).monodromy_eq_apply_one
    (γ := unitCircleLoop) (e := a) (Γ := rootLift n a)
    (rootLift_lifts n hn a) (rootLift_zero n a)
  have hv := congrArg Subtype.val h
  change (powerMonodromy n hn a).val.val = _ at hv
  exact hv.trans (rootLift_one n a)

def rootFiberPoint (n : ℕ) (hn : n ≠ 0) (j : ℕ) : PowerFiber n :=
  ⟨⟨rootPhase n ^ j, pow_ne_zero j (rootPhase_ne_zero n)⟩, by
    apply Subtype.ext
    change (rootPhase n ^ j) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, (rootPhase_primitive n hn).pow_eq_one, one_pow]⟩

theorem exists_rootFiberPoint (n : ℕ) (hn : n ≠ 0) (a : PowerFiber n) :
    ∃ j < n, rootFiberPoint n hn j = a := by
  letI : NeZero n := ⟨hn⟩
  obtain ⟨j, hjn, hj⟩ := (rootPhase_primitive n hn).eq_pow_of_pow_eq_one (powerFiber_pow n a)
  exact ⟨j, hjn, Subtype.ext (Subtype.ext hj)⟩

theorem powerMonodromy_pow_apply (n : ℕ) (hn : n ≠ 0) (k : ℕ) (a : PowerFiber n) :
    ((powerMonodromy n hn ^ k) a).val.val = a.val.val * rootPhase n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, powerMonodromy_apply, ih, pow_succ]
    ring

theorem powerMonodromy_sameCycle_base (n : ℕ) (hn : n ≠ 0) (a : PowerFiber n) :
    (powerMonodromy n hn).SameCycle (rootFiberPoint n hn 0) a := by
  obtain ⟨j, hjn, hj⟩ := exists_rootFiberPoint n hn a
  refine ⟨(j : ℤ), ?_⟩
  rw [zpow_natCast]
  apply Subtype.ext
  apply Subtype.ext
  rw [powerMonodromy_pow_apply]
  simpa only [rootFiberPoint, pow_zero, one_mul] using congrArg (fun z : PowerFiber n => z.val.val) hj

theorem powerMonodromy_isCycleOn_univ (n : ℕ) (hn : n ≠ 0) :
    (powerMonodromy n hn).IsCycleOn univ := by
  refine ⟨⟨(fun _ _ => trivial), (powerMonodromy n hn).injective.injOn, ?_⟩, ?_⟩
  · intro a _
    exact ⟨(powerMonodromy n hn).symm a, trivial, (powerMonodromy n hn).apply_symm_apply a⟩
  · intro a _ b _
    exact (powerMonodromy_sameCycle_base n hn a).symm.trans (powerMonodromy_sameCycle_base n hn b)

def rootFiberEquiv (n : ℕ) (hn : n ≠ 0) : Fin n ≃ PowerFiber n :=
  Equiv.ofBijective (fun j : Fin n => rootFiberPoint n hn j.val) ⟨by
    intro i j hij
    apply Fin.ext
    exact (rootPhase_primitive n hn).pow_inj i.isLt j.isLt
      (congrArg (fun z : PowerFiber n => z.val.val) hij), by
    intro a
    obtain ⟨j, hjn, hj⟩ := exists_rootFiberPoint n hn a
    exact ⟨⟨j, hjn⟩, hj⟩⟩

theorem powerFiber_finite (n : ℕ) (hn : n ≠ 0) : Finite (PowerFiber n) :=
  Finite.of_equiv (Fin n) (rootFiberEquiv n hn)

theorem powerFiber_nat_card (n : ℕ) (hn : n ≠ 0) : Nat.card (PowerFiber n) = n := by
  rw [Nat.card_congr (rootFiberEquiv n hn).symm]
  simp

theorem powerMonodromy_ne_fixed (n : ℕ) (hn : n ≠ 0) (hn2 : 2 ≤ n) (a : PowerFiber n) :
    powerMonodromy n hn a ≠ a := by
  intro h
  have hv := congrArg (fun z : PowerFiber n => z.val.val) h
  rw [powerMonodromy_apply] at hv
  have hEq : a.val.val * rootPhase n = a.val.val * 1 := by simpa only [mul_one] using hv
  exact (rootPhase_primitive n hn).ne_one (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2)
    (mul_left_cancel₀ a.val.property hEq)

theorem powerMonodromy_isCycle (n : ℕ) (hn : n ≠ 0) (hn2 : 2 ≤ n) :
    (powerMonodromy n hn).IsCycle :=
  ⟨rootFiberPoint n hn 0, powerMonodromy_ne_fixed n hn hn2 _,
    fun {a} _ => powerMonodromy_sameCycle_base n hn a⟩

theorem powerMonodromy_support (n : ℕ) (hn : n ≠ 0) (hn2 : 2 ≤ n)
    [Fintype (PowerFiber n)] : (powerMonodromy n hn).support = Finset.univ := by
  classical
  ext a
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  exact powerMonodromy_ne_fixed n hn hn2 a

theorem powerMonodromy_support_card (n : ℕ) (hn : n ≠ 0) (hn2 : 2 ≤ n)
    [Fintype (PowerFiber n)] : (powerMonodromy n hn).support.card = n := by
  rw [powerMonodromy_support n hn hn2, Finset.card_univ, ← Nat.card_eq_fintype_card,
    powerFiber_nat_card n hn]

theorem powerMonodromy_one (h1 : (1 : ℕ) ≠ 0) : powerMonodromy 1 h1 = 1 := by
  ext a
  rw [powerMonodromy_apply]
  simp [rootPhase, Complex.exp_two_pi_mul_I]

/-- The full cycle-factor ramification charge is exactly n-1, including the
one-sheet identity case, for the actual covering monodromy permutation. -/
theorem powerMonodromy_cycle_cost (n : ℕ) (hn : n ≠ 0) [Fintype (PowerFiber n)] :
    (∑ c ∈ (powerMonodromy n hn).cycleFactorsFinset, (c.support.card - 1)) = n - 1 := by
  classical
  by_cases h1 : n = 1
  · subst n
    rw [powerMonodromy_one]
    simp
  · have hn2 : 2 ≤ n := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ k =>
        cases k with
        | zero => exact (h1 rfl).elim
        | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
    rw [(powerMonodromy_isCycle n hn hn2).cycleFactorsFinset_eq_singleton]
    simp only [Finset.sum_singleton, powerMonodromy_support_card n hn hn2]

end NLAPowerMapMonodromy

end

/-! Actual conventional-array preparation and complete exact/observed source sign-direction programs. -/

namespace DeterministicSpectralRegularisation

open scoped BigOperators Matrix.Norms.L2Operator

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- Source families are conventionally contiguous by vector: coordinate j of
label i occupies two words at source+2*(n*i+j). Destinations are coordinate-major
coefficient tables. Register4 is +1 for exact data or -1 for conjugation. -/
def marshalPairProgram : Program := [
  .indexMul 3 1 12 1,
  .indexAdd 3 3 2 2,
  .indexMul 3 3 5 3,
  .indexAdd 6 24 3 4,
  .indexAdd 7 25 3 5,
  .read 0 6 6,
  .indexAdd 6 6 4 7,
  .read 1 6 8,
  .read 2 7 9,
  .indexAdd 7 7 4 10,
  .read 3 7 11,
  .mul 1 1 4 12,
  .mul 3 3 4 13,
  .indexMul 8 0 2 14,
  .indexAdd 8 8 1 15,
  .indexMul 8 8 5 16,
  .indexAdd 9 19 8 17,
  .indexAdd 10 22 8 18,
  .write 9 0 19,
  .indexAdd 9 9 4 20,
  .write 9 1 21,
  .write 10 2 22,
  .indexAdd 10 10 4 23,
  .write 10 3 24,
  .halt]

theorem marshalPairProgram_length : marshalPairProgram.length = 25 := by rfl

noncomputable def marshalPairMemory (memory : ℕ → ℝ) (m n i j sourceL sourceR destinationL destinationR : ℕ)
    (sigma : ℝ) : ℕ → ℝ :=
  let readL := sourceL + 2 * (n * i + j)
  let readR := sourceR + 2 * (n * i + j)
  let writeL := destinationL + 2 * (m * j + i)
  let writeR := destinationR + 2 * (m * j + i)
  Function.update (Function.update (Function.update (Function.update memory
    writeL (memory readL)) (writeL + 1) (memory (readL + 1) * sigma))
    writeR (memory readR)) (writeR + 1) (memory (readR + 1) * sigma)

noncomputable def marshalPairLoaded (s : MachineState) (n i j sourceL sourceR : ℕ) : MachineState :=
  let offset := 2 * (n * i + j)
  let idx := Function.update s.indices 3 (i * n)
  let idx := Function.update idx 3 (i * n + j)
  let idx := Function.update idx 3 ((i * n + j) * 2)
  let idx := Function.update idx 6 (sourceL + offset)
  let idx := Function.update idx 7 (sourceR + offset)
  let idx := Function.update idx 6 (sourceL + offset + 1)
  let idx := Function.update idx 7 (sourceR + offset + 1)
  let regs := Function.update s.registers 0 (s.memory (sourceL + offset))
  let regs := Function.update regs 1 (s.memory (sourceL + offset + 1))
  let regs := Function.update regs 2 (s.memory (sourceR + offset))
  let regs := Function.update regs 3 (s.memory (sourceR + offset + 1))
  {s with pc := 11, indices := idx, registers := regs}

noncomputable def marshalPairStored (s : MachineState) (m i j destinationL destinationR : ℕ)
    (sigma : ℝ) : MachineState :=
  let offset := 2 * (m * j + i)
  let idx := Function.update s.indices 8 (m * j)
  let idx := Function.update idx 8 (m * j + i)
  let idx := Function.update idx 8 ((m * j + i) * 2)
  let idx := Function.update idx 9 (destinationL + offset)
  let idx := Function.update idx 10 (destinationR + offset)
  let idx := Function.update idx 9 (destinationL + offset + 1)
  let idx := Function.update idx 10 (destinationR + offset + 1)
  let regs := Function.update s.registers 1 (s.registers 1 * sigma)
  let regs := Function.update regs 3 (s.registers 3 * sigma)
  let mem := Function.update (Function.update (Function.update (Function.update s.memory
    (destinationL + offset) (s.registers 0)) (destinationL + offset + 1) (s.registers 1 * sigma))
    (destinationR + offset) (s.registers 2)) (destinationR + offset + 1) (s.registers 3 * sigma)
  {s with pc := 24, indices := idx, registers := regs, memory := mem}

noncomputable def marshalPairResult (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR : ℕ) (sigma : ℝ) : MachineState :=
  marshalPairStored (marshalPairLoaded s n i j sourceL sourceR) m i j destinationL destinationR sigma

theorem marshalPairProgram_load (s : MachineState) (n i j sourceL sourceR : ℕ)
    (hpc : s.pc = 0) (hn : s.indices 12 = n) (hi : s.indices 1 = i) (hj : s.indices 2 = j)
    (hOne : s.indices 4 = 1) (hTwo : s.indices 5 = 2)
    (hSourceL : s.indices 24 = sourceL) (hSourceR : s.indices 25 = sourceR) :
    execute marshalPairProgram 11 s = some (marshalPairLoaded s n i j sourceL sourceR) := by
  simp (config := { maxSteps := 300000 }) [execute, step, marshalPairProgram, marshalPairLoaded,
    hpc, hn, hi, hj, hOne, hTwo, hSourceL, hSourceR,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]

theorem marshalPairProgram_store (s : MachineState) (m i j destinationL destinationR : ℕ) (sigma : ℝ)
    (hpc : s.pc = 11) (hm : s.indices 0 = m) (hi : s.indices 1 = i) (hj : s.indices 2 = j)
    (hOne : s.indices 4 = 1) (hTwo : s.indices 5 = 2)
    (hDestinationL : s.indices 19 = destinationL) (hDestinationR : s.indices 22 = destinationR)
    (hSigma : s.registers 4 = sigma) :
    execute marshalPairProgram 13 s = some (marshalPairStored s m i j destinationL destinationR sigma) := by
  simp (config := { maxSteps := 300000 }) [execute, step, marshalPairProgram, marshalPairStored,
    hpc, hm, hi, hj, hOne, hTwo, hDestinationL, hDestinationR, hSigma,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]

theorem marshalPairProgram_execute (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR : ℕ) (sigma : ℝ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hi : s.indices 1 = i) (hj : s.indices 2 = j)
    (hOne : s.indices 4 = 1) (hTwo : s.indices 5 = 2)
    (hSourceL : s.indices 24 = sourceL) (hSourceR : s.indices 25 = sourceR)
    (hDestinationL : s.indices 19 = destinationL) (hDestinationR : s.indices 22 = destinationR)
    (hSigma : s.registers 4 = sigma) :
    execute marshalPairProgram 24 s =
      some (marshalPairResult s m n i j sourceL sourceR destinationL destinationR sigma) := by
  rw [show 24 = 11 + 13 by decide, execute_add,
    marshalPairProgram_load s n i j sourceL sourceR hpc hn hi hj hOne hTwo hSourceL hSourceR,
    Option.bind_some]
  exact marshalPairProgram_store (marshalPairLoaded s n i j sourceL sourceR) m i j destinationL destinationR sigma
    rfl (by simpa [marshalPairLoaded] using hm) (by simpa [marshalPairLoaded] using hi)
    (by simpa [marshalPairLoaded] using hj) (by simpa [marshalPairLoaded] using hOne)
    (by simpa [marshalPairLoaded] using hTwo) (by simpa [marshalPairLoaded] using hDestinationL)
    (by simpa [marshalPairLoaded] using hDestinationR) (by simpa [marshalPairLoaded] using hSigma)
theorem marshalPairProgram_halted (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR : ℕ) (sigma : ℝ) :
    Halted marshalPairProgram (marshalPairResult s m n i j sourceL sourceR destinationL destinationR sigma) := by
  rfl


theorem marshalPairResult_memory (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR : ℕ) (sigma : ℝ) :
    (marshalPairResult s m n i j sourceL sourceR destinationL destinationR sigma).memory =
      marshalPairMemory s.memory m n i j sourceL sourceR destinationL destinationR sigma := by rfl

theorem marshalPairResult_index (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR r : ℕ) (sigma : ℝ)
    (h3 : r ≠ 3) (h6 : r ≠ 6) (h7 : r ≠ 7) (h8 : r ≠ 8) (h9 : r ≠ 9) (h10 : r ≠ 10) :
    (marshalPairResult s m n i j sourceL sourceR destinationL destinationR sigma).indices r = s.indices r := by
  simp [marshalPairResult, marshalPairLoaded, marshalPairStored, h3, h6, h7, h8, h9, h10]

theorem marshalPairResult_register (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR r : ℕ) (sigma : ℝ) (hr : 4 ≤ r) :
    (marshalPairResult s m n i j sourceL sourceR destinationL destinationR sigma).registers r = s.registers r := by
  simp [marshalPairResult, marshalPairLoaded, marshalPairStored,
    show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega, show r ≠ 3 by omega]

def marshalCoeffAddress (side : Bool) (destinationL destinationR m i j bit : ℕ) : ℕ :=
  (if side then destinationR else destinationL) + 2 * (m * j + i) + bit

noncomputable def marshalInputValue (memory : ℕ → ℝ) (side : Bool)
    (sourceL sourceR n i j bit : ℕ) (sigma : ℝ) : ℝ :=
  let source := if side then sourceR else sourceL
  if bit = 0 then memory (source + 2 * (n * i + j))
  else memory (source + 2 * (n * i + j) + 1) * sigma

theorem marshal_offset_bound (m n i j bit : ℕ) (hi : i < m) (hj : j < n) (hb : bit < 2) :
    2 * (m * j + i) + bit < 2 * m * n := by
  have hStep : m * (j + 1) ≤ m * n := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
  nlinarith

theorem marshal_offset_injective (m i j bit i' j' bit' : ℕ)
    (hi : i < m) (hi' : i' < m) (hb : bit < 2) (hb' : bit' < 2)
    (hEq : 2 * (m * j + i) + bit = 2 * (m * j' + i') + bit') :
    i = i' ∧ j = j' ∧ bit = bit' := by
  have hBit : bit = bit' := by omega
  have hSum : m * j + i = m * j' + i' := by omega
  have hMod := congrArg (fun x : ℕ => x % m) hSum
  have hI : i = i' := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] using hMod
  have hm : 0 < m := by omega
  have hJ : j = j' := by
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hlt | hgt
    · have hStep : m * (j + 1) ≤ m * j' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
      nlinarith
    · have hStep : m * (j' + 1) ≤ m * j := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hgt)
      nlinarith
  exact ⟨hI, hJ, hBit⟩

theorem marshalCoeffAddress_injective (destinationL destinationR m n i j bit i' j' bit' : ℕ)
    (side side' : Bool) (hi : i < m) (hj : j < n) (hi' : i' < m) (hj' : j' < n)
    (hb : bit < 2) (hb' : bit' < 2) (hSeparate : destinationL + 2 * m * n ≤ destinationR)
    (hEq : marshalCoeffAddress side destinationL destinationR m i j bit =
      marshalCoeffAddress side' destinationL destinationR m i' j' bit') :
    side = side' ∧ i = i' ∧ j = j' ∧ bit = bit' := by
  have hBound := marshal_offset_bound m n i j bit hi hj hb
  have hBound' := marshal_offset_bound m n i' j' bit' hi' hj' hb'
  cases side <;> cases side'
  · have hOff : 2 * (m * j + i) + bit = 2 * (m * j' + i') + bit' := by
      simpa only [marshalCoeffAddress, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
        Nat.add_left_cancel_iff] using hEq
    exact ⟨rfl, marshal_offset_injective m i j bit i' j' bit' hi hi' hb hb' hOff⟩
  · simp only [marshalCoeffAddress, Bool.false_eq_true, ↓reduceIte] at hEq
    omega
  · simp only [marshalCoeffAddress, Bool.false_eq_true, ↓reduceIte] at hEq
    omega
  · have hOff : 2 * (m * j + i) + bit = 2 * (m * j' + i') + bit' := by
      simpa only [marshalCoeffAddress, ↓reduceIte, Nat.add_assoc, Nat.add_left_cancel_iff] using hEq
    exact ⟨rfl, marshal_offset_injective m i j bit i' j' bit' hi hi' hb hb' hOff⟩

theorem marshalPairMemory_outside (memory : ℕ → ℝ)
    (m n i j sourceL sourceR destinationL destinationR k : ℕ) (sigma : ℝ)
    (hL0 : k ≠ destinationL + 2 * (m * j + i))
    (hL1 : k ≠ destinationL + 2 * (m * j + i) + 1)
    (hR0 : k ≠ destinationR + 2 * (m * j + i))
    (hR1 : k ≠ destinationR + 2 * (m * j + i) + 1) :
    marshalPairMemory memory m n i j sourceL sourceR destinationL destinationR sigma k = memory k := by
  simp [marshalPairMemory, hL0, hL1, hR0, hR1]

theorem marshalPairMemory_above (memory : ℕ → ℝ)
    (m n i j sourceL sourceR destinationL destinationR limit k : ℕ) (sigma : ℝ)
    (hi : i < m) (hj : j < n)
    (hL : destinationL + 2 * m * n ≤ limit) (hR : destinationR + 2 * m * n ≤ limit)
    (hk : limit ≤ k) :
    marshalPairMemory memory m n i j sourceL sourceR destinationL destinationR sigma k = memory k := by
  have hOff := marshal_offset_bound m n i j 1 hi hj (by omega)
  apply marshalPairMemory_outside <;> omega

theorem marshalPairMemory_value (memory : ℕ → ℝ)
    (m n i j sourceL sourceR destinationL destinationR bit : ℕ) (sigma : ℝ) (side : Bool)
    (hi : i < m) (hj : j < n) (hb : bit < 2)
    (hSeparate : destinationL + 2 * m * n ≤ destinationR) :
    marshalPairMemory memory m n i j sourceL sourceR destinationL destinationR sigma
      (marshalCoeffAddress side destinationL destinationR m i j bit) =
        marshalInputValue memory side sourceL sourceR n i j bit sigma := by
  have hOff := marshal_offset_bound m n i j 1 hi hj (by omega)
  have hBefore : destinationL + 2 * (m * j + i) + 1 < destinationR + 2 * (m * j + i) := by omega
  have hBit : bit = 0 ∨ bit = 1 := by omega
  cases side <;> rcases hBit with rfl | rfl
  all_goals
    simp [marshalCoeffAddress, marshalInputValue, marshalPairMemory, Function.update_apply] <;>
      split_ifs <;> first | rfl | omega

theorem marshalPairMemory_old_value (memory : ℕ → ℝ)
    (m n i j sourceL sourceR destinationL destinationR i' j' bit : ℕ) (sigma : ℝ) (side : Bool)
    (hi : i < m) (hj : j < n) (hi' : i' < m) (hj' : j' < n) (hb : bit < 2)
    (hSeparate : destinationL + 2 * m * n ≤ destinationR) (hDifferent : i' ≠ i ∨ j' ≠ j) :
    marshalPairMemory memory m n i j sourceL sourceR destinationL destinationR sigma
      (marshalCoeffAddress side destinationL destinationR m i' j' bit) =
        memory (marshalCoeffAddress side destinationL destinationR m i' j' bit) := by
  have hAvoid (s : Bool) (b : ℕ) (hb' : b < 2) :
      marshalCoeffAddress side destinationL destinationR m i' j' bit ≠
        marshalCoeffAddress s destinationL destinationR m i j b := by
    intro hEq
    have h := marshalCoeffAddress_injective destinationL destinationR m n i' j' bit i j b side s
      hi' hj' hi hj hb hb' hSeparate hEq
    exact hDifferent.elim (fun hNe => hNe h.2.1) (fun hNe => hNe h.2.2.1)
  apply marshalPairMemory_outside
  · exact hAvoid false 0 (by omega)
  · exact hAvoid false 1 (by omega)
  · exact hAvoid true 0 (by omega)
  · exact hAvoid true 1 (by omega)


def MarshalPairIndexStable (r : ℕ) : Prop := r ≠ 3 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10

theorem marshalPair_in_caller (before after : Program) (stop : Instruction) (s : MachineState)
    (m n i j sourceL sourceR destinationL destinationR : ℕ) (sigma : ℝ)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hi : s.indices 1 = i) (hj : s.indices 2 = j) (hOne : s.indices 4 = 1) (hTwo : s.indices 5 = 2)
    (hSourceL : s.indices 24 = sourceL) (hSourceR : s.indices 25 = sourceR)
    (hDestinationL : s.indices 19 = destinationL) (hDestinationR : s.indices 22 = destinationR)
    (hSigma : s.registers 4 = sigma) :
    ∃ final : MachineState,
      execute (embedProgram before marshalPairProgram after stop) 24 s = some final ∧
      (embedProgram before marshalPairProgram after stop)[final.pc]? = some stop ∧
      final.memory = marshalPairMemory s.memory m n i j sourceL sourceR destinationL destinationR sigma ∧
      (∀ r, MarshalPairIndexStable r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  let result := marshalPairResult initial m n i j sourceL sourceR destinationL destinationR sigma
  have he := marshalPairProgram_execute initial m n i j sourceL sourceR destinationL destinationR sigma
    rfl hm hn hi hj hOne hTwo hSourceL hSourceR hDestinationL hDestinationR hSigma
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hStart] using embedProgram_execute before marshalPairProgram after stop 24 initial result he
  · exact embedProgram_halt_target before marshalPairProgram after stop result (marshalPairProgram_halted _ _ _ _ _ _ _ _ _ _)
  · exact marshalPairResult_memory _ _ _ _ _ _ _ _ _ _
  · intro r hr
    exact marshalPairResult_index initial m n i j sourceL sourceR destinationL destinationR r sigma
      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
  · exact fun r hr => marshalPairResult_register initial m n i j sourceL sourceR destinationL destinationR r sigma hr

def marshalWeightProgram (unitWeights : Bool) : Program := [
  .indexAdd 6 26 1 1,
  (if unitWeights then .literal 0 1 2 else .read 0 6 2),
  .indexMul 7 1 11 3,
  .indexAdd 7 7 13 4,
  .write 7 0 5,
  .halt]

theorem marshalWeightProgram_length (unitWeights : Bool) : (marshalWeightProgram unitWeights).length = 6 := by rfl

noncomputable def marshalWeightValue (unitWeights : Bool) (memory : ℕ → ℝ) (source i : ℕ) : ℝ :=
  if unitWeights then 1 else memory (source + i)

noncomputable def marshalWeightResult (unitWeights : Bool) (s : MachineState) (source i : ℕ) : MachineState :=
  let value := marshalWeightValue unitWeights s.memory source i
  let idx := Function.update (Function.update (Function.update s.indices 6 (source + i)) 7 (i * 8)) 7 (i * 8 + 7)
  {s with
    pc := 5
    indices := idx
    registers := Function.update s.registers 0 value
    memory := Function.update s.memory (8 * i + 7) value}

theorem marshalWeightProgram_execute (unitWeights : Bool) (s : MachineState) (source i : ℕ)
    (hpc : s.pc = 0) (hi : s.indices 1 = i) (hEight : s.indices 11 = 8)
    (hSeven : s.indices 13 = 7) (hSource : s.indices 26 = source) :
    execute (marshalWeightProgram unitWeights) 5 s = some (marshalWeightResult unitWeights s source i) := by
  cases unitWeights <;>
    simp [execute, step, marshalWeightProgram, marshalWeightResult, marshalWeightValue,
      hpc, hi, hEight, hSeven, hSource, Nat.mul_comm]

theorem marshalWeight_in_caller (before after : Program) (stop : Instruction) (unitWeights : Bool)
    (s : MachineState) (source i : ℕ) (hpc : s.pc = before.length)
    (hi : s.indices 1 = i) (hEight : s.indices 11 = 8) (hSeven : s.indices 13 = 7)
    (hSource : s.indices 26 = source) :
    ∃ final : MachineState,
      execute (embedProgram before (marshalWeightProgram unitWeights) after stop) 5 s = some final ∧
      (embedProgram before (marshalWeightProgram unitWeights) after stop)[final.pc]? = some stop ∧
      final.memory = Function.update s.memory (8 * i + 7) (marshalWeightValue unitWeights s.memory source i) ∧
      (∀ r, r ≠ 6 → r ≠ 7 → final.indices r = s.indices r) ∧
      (∀ r, r ≠ 0 → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  let result := marshalWeightResult unitWeights initial source i
  have he := marshalWeightProgram_execute unitWeights initial source i rfl hi hEight hSeven hSource
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨relocateState before.length result, ?_, ?_, rfl, ?_, ?_⟩
  · simpa only [hStart] using embedProgram_execute before (marshalWeightProgram unitWeights) after stop 5 initial result he
  · exact embedProgram_halt_target before (marshalWeightProgram unitWeights) after stop result rfl
  · intro r h6 h7
    simp [result, marshalWeightResult, initial, relocateState, h6, h7]
  · intro r h0
    simp [result, marshalWeightResult, initial, relocateState, h0]

/-- Sixteen actual setup operations, two nested counted loops, pair transfers,
and weight copies/literals; every address constant is initialized by the code. -/
def marshalInputsPrefix (sigma : ℚ) : Program := [
  .indexLiteral 6 10 1, .indexMul 19 0 6 2,
  .indexLiteral 6 3 3, .indexAdd 19 19 6 4,
  .indexMul 20 0 12 5, .indexLiteral 6 2 6, .indexMul 20 20 6 7,
  .indexAdd 22 19 20 8, .indexAdd 22 22 12 9, .indexAdd 22 22 12 10,
  .indexLiteral 4 1 11, .indexLiteral 5 2 12,
  .indexLiteral 11 8 13, .indexLiteral 13 7 14, .indexLiteral 1 0 15,
  .literal 4 sigma 16,
  .indexBranchLT 1 0 17 50,
  .indexLiteral 2 0 18,
  .indexBranchLT 2 12 19 44]

def marshalInputsPairCode : Program := marshalPairProgram.map (relocateInstruction 19 (.indexAdd 2 2 4 18))

def marshalInputsWeightCode (unitWeights : Bool) : Program :=
  (marshalWeightProgram unitWeights).map (relocateInstruction 44 (.indexAdd 1 1 4 16))

def marshalInputsBeforeWeight (sigma : ℚ) : Program := marshalInputsPrefix sigma ++ marshalInputsPairCode

def marshalInputsProgram (sigma : ℚ) (unitWeights : Bool) : Program :=
  marshalInputsBeforeWeight sigma ++ marshalInputsWeightCode unitWeights ++ [.halt]

theorem marshalInputs_context_lengths (sigma : ℚ) (unitWeights : Bool) :
    (marshalInputsPrefix sigma).length = 19 ∧ (marshalInputsBeforeWeight sigma).length = 44 ∧
      (marshalInputsProgram sigma unitWeights).length = 51 := by
  simp [marshalInputsPrefix, marshalInputsBeforeWeight, marshalInputsPairCode, marshalInputsWeightCode,
    marshalInputsProgram, marshalPairProgram_length, marshalWeightProgram_length]

theorem marshalInputsProgram_pair (sigma : ℚ) (unitWeights : Bool) :
    marshalInputsProgram sigma unitWeights = embedProgram (marshalInputsPrefix sigma) marshalPairProgram
      (marshalInputsWeightCode unitWeights ++ [.halt]) (.indexAdd 2 2 4 18) := by
  simp only [marshalInputsProgram, marshalInputsBeforeWeight, marshalInputsPairCode, embedProgram,
    (marshalInputs_context_lengths sigma unitWeights).1, List.append_assoc]

theorem marshalInputsProgram_weight (sigma : ℚ) (unitWeights : Bool) :
    marshalInputsProgram sigma unitWeights = embedProgram (marshalInputsBeforeWeight sigma)
      (marshalWeightProgram unitWeights) [.halt] (.indexAdd 1 1 4 16) := by
  simp only [marshalInputsProgram, marshalInputsWeightCode, embedProgram,
    (marshalInputs_context_lengths sigma unitWeights).2.1]

theorem marshalInputsProgram_outer (sigma : ℚ) (unitWeights : Bool) :
    (marshalInputsProgram sigma unitWeights)[16]? = some (.indexBranchLT 1 0 17 50) := by rfl

theorem marshalInputsProgram_reset (sigma : ℚ) (unitWeights : Bool) :
    (marshalInputsProgram sigma unitWeights)[17]? = some (.indexLiteral 2 0 18) := by rfl

theorem marshalInputsProgram_inner (sigma : ℚ) (unitWeights : Bool) :
    (marshalInputsProgram sigma unitWeights)[18]? = some (.indexBranchLT 2 12 19 44) := by rfl

theorem marshalInputsProgram_exit (sigma : ℚ) (unitWeights : Bool) :
    (marshalInputsProgram sigma unitWeights)[50]? = some .halt := by rfl


theorem marshal_layout (m n : ℕ) :
    outerCoefficientBase m + 2 * m * n ≤ twoPassRightBase m n ∧
    outerCoefficientBase m + 2 * m * n ≤ scaledOutputBase m n ∧
    twoPassRightBase m n + 2 * m * n = scaledOutputBase m n ∧
    outerCoefficientBase m ≤ scaledOutputBase m n := by
  dsimp [scaledOutputBase, twoPassRightBase, outerSignBase, outerCoefficientBase]
  omega

theorem marshal_weight_address_lt (m i : ℕ) (hi : i < m) : 8 * i + 7 < outerCoefficientBase m := by
  dsimp [outerCoefficientBase]
  omega

theorem marshalCoeffAddress_ge (m n i j bit : ℕ) (side : Bool) :
    outerCoefficientBase m ≤ marshalCoeffAddress side (outerCoefficientBase m) (twoPassRightBase m n) m i j bit := by
  have h := (marshal_layout m n).1
  cases side <;> simp only [marshalCoeffAddress, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem marshalInputValue_eq_of_protected (initial memory : ℕ → ℝ)
    (m n sourceL sourceR i j bit : ℕ) (sigma : ℝ) (side : Bool)
    (hProtected : ∀ k, scaledOutputBase m n ≤ k → memory k = initial k)
    (hL : scaledOutputBase m n ≤ sourceL) (hR : scaledOutputBase m n ≤ sourceR) :
    marshalInputValue memory side sourceL sourceR n i j bit sigma =
      marshalInputValue initial side sourceL sourceR n i j bit sigma := by
  cases side <;> simp only [marshalInputValue, Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> rw [hProtected _ (by omega)]

theorem marshalWeightValue_eq_of_protected (initial memory : ℕ → ℝ)
    (m n source i : ℕ) (unitWeights : Bool)
    (hProtected : ∀ k, scaledOutputBase m n ≤ k → memory k = initial k)
    (hSource : unitWeights = false → scaledOutputBase m n ≤ source) :
    marshalWeightValue unitWeights memory source i = marshalWeightValue unitWeights initial source i := by
  cases unitWeights
  · exact hProtected _ (by have h := hSource rfl; omega)
  · rfl

/-- Pure data invariant for the actual loops: all completed labels, the current
partial label, initialized weights, and every original high memory cell. -/
structure MarshalData (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights : ℕ)
    (sigma : ℝ) (unitWeights : Bool) (rows columns : ℕ) (memory : ℕ → ℝ) : Prop where
  outside : ∀ k, scaledOutputBase m n ≤ k → memory k = initial k
  complete : ∀ i < rows, ∀ j < n, ∀ side : Bool, ∀ bit < 2,
    memory (marshalCoeffAddress side (outerCoefficientBase m) (twoPassRightBase m n) m i j bit) =
      marshalInputValue initial side sourceL sourceR n i j bit sigma
  current : ∀ j < columns, ∀ side : Bool, ∀ bit < 2,
    memory (marshalCoeffAddress side (outerCoefficientBase m) (twoPassRightBase m n) m rows j bit) =
      marshalInputValue initial side sourceL sourceR n rows j bit sigma
  weights : ∀ i < rows, memory (8 * i + 7) = marshalWeightValue unitWeights initial sourceWeights i

theorem marshalData_initial (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights : ℕ)
    (sigma : ℝ) (unitWeights : Bool) :
    MarshalData initial m n sourceL sourceR sourceWeights sigma unitWeights 0 0 initial := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩ <;> intros <;> omega

theorem marshalData_pair (initial memory : ℕ → ℝ) (m n sourceL sourceR sourceWeights i j : ℕ)
    (sigma : ℝ) (unitWeights : Bool)
    (h : MarshalData initial m n sourceL sourceR sourceWeights sigma unitWeights i j memory)
    (hi : i < m) (hj : j < n)
    (hSourceL : scaledOutputBase m n ≤ sourceL) (hSourceR : scaledOutputBase m n ≤ sourceR) :
    MarshalData initial m n sourceL sourceR sourceWeights sigma unitWeights i (j + 1)
      (marshalPairMemory memory m n i j sourceL sourceR (outerCoefficientBase m) (twoPassRightBase m n) sigma) := by
  have hLayout := marshal_layout m n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [marshalPairMemory_above memory m n i j sourceL sourceR (outerCoefficientBase m)
      (twoPassRightBase m n) (scaledOutputBase m n) k sigma hi hj hLayout.2.1 (by omega) hk]
    exact h.outside k hk
  · intro i' hi' j' hj' side bit hb
    rw [marshalPairMemory_old_value memory m n i j sourceL sourceR (outerCoefficientBase m)
      (twoPassRightBase m n) i' j' bit sigma side hi hj (by omega) hj' hb hLayout.1 (Or.inl (by omega))]
    exact h.complete i' hi' j' hj' side bit hb
  · intro j' hj' side bit hb
    by_cases hPast : j' < j
    · rw [marshalPairMemory_old_value memory m n i j sourceL sourceR (outerCoefficientBase m)
        (twoPassRightBase m n) i j' bit sigma side hi hj hi (by omega) hb hLayout.1 (Or.inr (by omega))]
      exact h.current j' hPast side bit hb
    · have hCurrent : j' = j := by omega
      subst j'
      rw [marshalPairMemory_value memory m n i j sourceL sourceR (outerCoefficientBase m)
        (twoPassRightBase m n) bit sigma side hi hj hb hLayout.1]
      exact marshalInputValue_eq_of_protected initial memory m n sourceL sourceR i j bit sigma side
        h.outside hSourceL hSourceR
  · intro i' hi'
    have hWeight := marshal_weight_address_lt m i' (by omega)
    have hBase : outerCoefficientBase m ≤ twoPassRightBase m n := by omega
    rw [marshalPairMemory_outside memory m n i j sourceL sourceR (outerCoefficientBase m)
      (twoPassRightBase m n) (8 * i' + 7) sigma (by omega) (by omega) (by omega) (by omega)]
    exact h.weights i' hi'

theorem marshalData_weight (initial memory : ℕ → ℝ) (m n sourceL sourceR sourceWeights i : ℕ)
    (sigma : ℝ) (unitWeights : Bool)
    (h : MarshalData initial m n sourceL sourceR sourceWeights sigma unitWeights i n memory)
    (hi : i < m) (hSource : unitWeights = false → scaledOutputBase m n ≤ sourceWeights) :
    MarshalData initial m n sourceL sourceR sourceWeights sigma unitWeights (i + 1) 0
      (Function.update memory (8 * i + 7) (marshalWeightValue unitWeights memory sourceWeights i)) := by
  have hWeight := marshal_weight_address_lt m i hi
  have hBase := (marshal_layout m n).2.2.2
  have hValue := marshalWeightValue_eq_of_protected initial memory m n sourceWeights i unitWeights h.outside hSource
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Function.update_apply, ite_eq_right (by omega : k ≠ 8 * i + 7)]
    exact h.outside k hk
  · intro i' hi' j hj side bit hb
    have hAddress := marshalCoeffAddress_ge m n i' j bit side
    rw [Function.update_apply, ite_eq_right (by omega : marshalCoeffAddress side (outerCoefficientBase m) (twoPassRightBase m n) m i' j bit ≠ 8 * i + 7)]
    by_cases hPast : i' < i
    · exact h.complete i' hPast j hj side bit hb
    · have hCurrent : i' = i := by omega
      subst i'
      exact h.current j hj side bit hb
  · intro j hj
    omega
  · intro i' hi'
    by_cases hPast : i' < i
    · rw [Function.update_apply, ite_eq_right (by omega : 8 * i' + 7 ≠ 8 * i + 7)]
      exact h.weights i' hPast
    · have hCurrent : i' = i := by omega
      subst i'
      simpa [Function.update_apply] using hValue


def marshalConstantSlots : List ℕ := [0, 4, 5, 11, 12, 13, 19, 22, 24, 25, 26]

structure MarshalConstants (m n sourceL sourceR sourceWeights : ℕ) (sigma : ℝ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  coordinates : s.indices 12 = n
  one : s.indices 4 = 1
  two : s.indices 5 = 2
  eight : s.indices 11 = 8
  seven : s.indices 13 = 7
  destinationL : s.indices 19 = outerCoefficientBase m
  destinationR : s.indices 22 = twoPassRightBase m n
  sourceL : s.indices 24 = sourceL
  sourceR : s.indices 25 = sourceR
  sourceWeights : s.indices 26 = sourceWeights
  sigmaValue : s.registers 4 = sigma

theorem marshalConstants_transport (m n sourceL sourceR sourceWeights : ℕ) (sigma : ℝ) (s t : MachineState)
    (h : MarshalConstants m n sourceL sourceR sourceWeights sigma s)
    (hIndices : ∀ r, r ∈ marshalConstantSlots → t.indices r = s.indices r)
    (hSigma : t.registers 4 = s.registers 4) : MarshalConstants m n sourceL sourceR sourceWeights sigma t := by
  exact ⟨(hIndices 0 (by simp [marshalConstantSlots])).trans h.dimension,
    (hIndices 12 (by simp [marshalConstantSlots])).trans h.coordinates,
    (hIndices 4 (by simp [marshalConstantSlots])).trans h.one,
    (hIndices 5 (by simp [marshalConstantSlots])).trans h.two,
    (hIndices 11 (by simp [marshalConstantSlots])).trans h.eight,
    (hIndices 13 (by simp [marshalConstantSlots])).trans h.seven,
    (hIndices 19 (by simp [marshalConstantSlots])).trans h.destinationL,
    (hIndices 22 (by simp [marshalConstantSlots])).trans h.destinationR,
    (hIndices 24 (by simp [marshalConstantSlots])).trans h.sourceL,
    (hIndices 25 (by simp [marshalConstantSlots])).trans h.sourceR,
    (hIndices 26 (by simp [marshalConstantSlots])).trans h.sourceWeights,
    hSigma.trans h.sigmaValue⟩

theorem marshalConstantSlots_pair (r : ℕ) (hr : r ∈ marshalConstantSlots) : MarshalPairIndexStable r := by
  simp [marshalConstantSlots] at hr
  dsimp [MarshalPairIndexStable]
  omega

theorem marshalConstantSlots_distinct (r : ℕ) (hr : r ∈ marshalConstantSlots) :
    r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 := by
  simp [marshalConstantSlots] at hr
  omega

theorem marshalConstants_bump (m n sourceL sourceR sourceWeights : ℕ) (sigma : ℝ) (s : MachineState)
    (counter header : ℕ) (hc : counter = 1 ∨ counter = 2)
    (h : MarshalConstants m n sourceL sourceR sourceWeights sigma s) :
    MarshalConstants m n sourceL sourceR sourceWeights sigma (countedLoopBump s counter 4 header) := by
  apply marshalConstants_transport _ _ _ _ _ _ s _ h
  · intro r hr
    have hDistinct := marshalConstantSlots_distinct r hr
    have hNe : r ≠ counter := by omega
    simp [countedLoopBump, hNe]
  · rfl

theorem marshalConstants_pc (m n sourceL sourceR sourceWeights pc : ℕ) (sigma : ℝ) (s : MachineState)
    (h : MarshalConstants m n sourceL sourceR sourceWeights sigma s) :
    MarshalConstants m n sourceL sourceR sourceWeights sigma {s with pc := pc} :=
  marshalConstants_transport _ _ _ _ _ _ s _ h (fun _ _ => rfl) rfl

noncomputable def marshalInputsReady (s : MachineState) (m n : ℕ) (sigma : ℚ) : MachineState :=
  let idx := Function.update s.indices 6 10
  let idx := Function.update idx 19 (m * 10)
  let idx := Function.update idx 6 3
  let idx := Function.update idx 19 (m * 10 + 3)
  let idx := Function.update idx 20 (m * n)
  let idx := Function.update idx 6 2
  let idx := Function.update idx 20 (m * n * 2)
  let idx := Function.update idx 22 (outerCoefficientBase m + 2 * m * n)
  let idx := Function.update idx 22 (outerCoefficientBase m + 2 * m * n + n)
  let idx := Function.update idx 22 (twoPassRightBase m n)
  let idx := Function.update idx 4 1
  let idx := Function.update idx 5 2
  let idx := Function.update idx 11 8
  let idx := Function.update idx 13 7
  let idx := Function.update idx 1 0
  {s with
    pc := 16
    indices := idx
    registers := Function.update s.registers 4 (sigma : ℝ)}

theorem marshalInputsProgram_prefix (sigma : ℚ) (unitWeights : Bool) (j : ℕ) (hj : j < 19) :
    (marshalInputsProgram sigma unitWeights)[j]? = (marshalInputsPrefix sigma)[j]? := by
  rw [marshalInputsProgram_pair]
  simp only [embedProgram, List.append_assoc]
  exact List.getElem?_append_left (by simpa only [(marshalInputs_context_lengths sigma unitWeights).1] using hj)

theorem marshalInputsProgram_setup (sigma : ℚ) (unitWeights : Bool) (s : MachineState) (m n : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute (marshalInputsProgram sigma unitWeights) 16 s = some (marshalInputsReady s m n sigma) := by
  have hp0 := marshalInputsProgram_prefix sigma unitWeights 0 (by omega)
  have hp1 := marshalInputsProgram_prefix sigma unitWeights 1 (by omega)
  have hp2 := marshalInputsProgram_prefix sigma unitWeights 2 (by omega)
  have hp3 := marshalInputsProgram_prefix sigma unitWeights 3 (by omega)
  have hp4 := marshalInputsProgram_prefix sigma unitWeights 4 (by omega)
  have hp5 := marshalInputsProgram_prefix sigma unitWeights 5 (by omega)
  have hp6 := marshalInputsProgram_prefix sigma unitWeights 6 (by omega)
  have hp7 := marshalInputsProgram_prefix sigma unitWeights 7 (by omega)
  have hp8 := marshalInputsProgram_prefix sigma unitWeights 8 (by omega)
  have hp9 := marshalInputsProgram_prefix sigma unitWeights 9 (by omega)
  have hp10 := marshalInputsProgram_prefix sigma unitWeights 10 (by omega)
  have hp11 := marshalInputsProgram_prefix sigma unitWeights 11 (by omega)
  have hp12 := marshalInputsProgram_prefix sigma unitWeights 12 (by omega)
  have hp13 := marshalInputsProgram_prefix sigma unitWeights 13 (by omega)
  have hp14 := marshalInputsProgram_prefix sigma unitWeights 14 (by omega)
  have hp15 := marshalInputsProgram_prefix sigma unitWeights 15 (by omega)
  simp (config := { maxSteps := 500000 }) [execute, step, hp0, hp1, hp2, hp3, hp4, hp5,
    hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, marshalInputsPrefix,
    marshalInputsReady, hpc, hm, hn, twoPassRightBase, outerSignBase, outerCoefficientBase,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
  all_goals simp only [Nat.mul_two, Nat.add_assoc]

theorem marshalInputsReady_constants (s : MachineState) (m n sourceL sourceR sourceWeights : ℕ) (sigma : ℚ)
    (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hSL : s.indices 24 = sourceL) (hSR : s.indices 25 = sourceR) (hSW : s.indices 26 = sourceWeights) :
    MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) (marshalInputsReady s m n sigma) := by
  constructor <;> simp [marshalInputsReady, hm, hn, hSL, hSR, hSW, outerCoefficientBase, Nat.mul_comm]


def MarshalInnerInvariant (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights : ℕ)
    (sigma : ℚ) (unitWeights : Bool) (i j : ℕ) (s : MachineState) : Prop :=
  MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) s ∧ s.indices 1 = i ∧
    MarshalData initial m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights i j s.memory

theorem marshalInputsProgram_inner_execution (sigma : ℚ) (unitWeights : Bool)
    (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights i : ℕ) (s : MachineState)
    (hi : i < m) (hpc : s.pc = 18) (hZero : s.indices 2 = 0)
    (hInv : MarshalInnerInvariant initial m n sourceL sourceR sourceWeights sigma unitWeights i 0 s)
    (hSourceL : scaledOutputBase m n ≤ sourceL) (hSourceR : scaledOutputBase m n ≤ sourceR) :
    ∃ (t : ℕ) (final : MachineState),
      execute (marshalInputsProgram sigma unitWeights) t s = some final ∧ final.pc = 44 ∧
      MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final ∧ final.indices 1 = i ∧
      MarshalData initial m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights i n final.memory ∧
      t ≤ 26 * n + 1 := by
  have hBody : ∀ (j : ℕ) (u : MachineState), j < n → u.pc = 18 →
      u.indices 2 = j → u.indices 12 = n → u.indices 4 = 1 →
      MarshalInnerInvariant initial m n sourceL sourceR sourceWeights sigma unitWeights i j u →
      ∃ (t : ℕ) (v : MachineState),
        execute (marshalInputsProgram sigma unitWeights) t {u with pc := 19} = some v ∧ t ≤ 24 ∧
        (marshalInputsProgram sigma unitWeights)[v.pc]? = some (.indexAdd 2 2 4 18) ∧
        v.indices 2 = j ∧ v.indices 12 = n ∧ v.indices 4 = 1 ∧
        MarshalInnerInvariant initial m n sourceL sourceR sourceWeights sigma unitWeights i (j + 1)
          (countedLoopBump v 2 4 18) := by
    intro j u hj _ hCounter _ _ hU
    rcases hU with ⟨hConst, hRow, hData⟩
    obtain ⟨v, he, hat, hMemory, hIndices, hRegisters⟩ :=
      marshalPair_in_caller (marshalInputsPrefix sigma) (marshalInputsWeightCode unitWeights ++ [.halt])
        (.indexAdd 2 2 4 18) {u with pc := 19} m n i j sourceL sourceR
        (outerCoefficientBase m) (twoPassRightBase m n) (sigma : ℝ)
        (by simp only [(marshalInputs_context_lengths sigma unitWeights).1])
        hConst.dimension hConst.coordinates hRow hCounter hConst.one hConst.two
        hConst.sourceL hConst.sourceR hConst.destinationL hConst.destinationR hConst.sigmaValue
    rw [← marshalInputsProgram_pair sigma unitWeights] at he hat
    have hConstV : MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) v :=
      marshalConstants_transport _ _ _ _ _ _ u v hConst
        (fun r hr => hIndices r (marshalConstantSlots_pair r hr)) (hRegisters 4 (by omega))
    have hDataV := marshalData_pair initial u.memory m n sourceL sourceR sourceWeights i j
      (sigma : ℝ) unitWeights hData hi hj hSourceL hSourceR
    rw [← hMemory] at hDataV
    have hRowV : v.indices 1 = i := (hIndices 1 (by simp [MarshalPairIndexStable])).trans hRow
    have hRowBump : (countedLoopBump v 2 4 18).indices 1 = i := by
      simpa [countedLoopBump] using hRowV
    refine ⟨24, v, he, le_rfl, hat, (hIndices 2 (by simp [MarshalPairIndexStable])).trans hCounter,
      hConstV.coordinates, hConstV.one, ?_⟩
    exact ⟨marshalConstants_bump m n sourceL sourceR sourceWeights (sigma : ℝ) v 2 18 (Or.inr rfl) hConstV,
      hRowBump, hDataV⟩
  obtain ⟨t, final, he, hp, hCounter, hLimit, hOne, hFinalInv, ht⟩ :=
    countedLoop_execution_at (marshalInputsProgram sigma unitWeights) 2 12 4 18 19 44 n 24
      (by decide) (by decide) (marshalInputsProgram_inner sigma unitWeights)
      (MarshalInnerInvariant initial m n sourceL sourceR sourceWeights sigma unitWeights i)
      hBody n 0 s (by omega) hpc hZero hInv.1.coordinates hInv.1.one hInv
  refine ⟨t, final, he, hp, ?_, hFinalInv.2.1, hFinalInv.2.2, ?_⟩
  · exact marshalConstants_transport _ _ _ _ _ _ {final with pc := 18} final hFinalInv.1
      (fun _ _ => rfl) rfl
  · simpa [Nat.mul_comm] using ht


def MarshalOuterInvariant (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights : ℕ)
    (sigma : ℚ) (unitWeights : Bool) (i : ℕ) (s : MachineState) : Prop :=
  MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) s ∧
    MarshalData initial m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights i 0 s.memory

theorem marshalInputsProgram_row_execution (sigma : ℚ) (unitWeights : Bool)
    (initial : ℕ → ℝ) (m n sourceL sourceR sourceWeights i : ℕ) (s : MachineState)
    (hi : i < m) (hpc : s.pc = 17) (hRow : s.indices 1 = i)
    (hConst : MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) s)
    (hData : MarshalData initial m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights i 0 s.memory)
    (hSourceL : scaledOutputBase m n ≤ sourceL) (hSourceR : scaledOutputBase m n ≤ sourceR)
    (hSourceWeights : unitWeights = false → scaledOutputBase m n ≤ sourceWeights) :
    ∃ (t : ℕ) (final : MachineState),
      execute (marshalInputsProgram sigma unitWeights) t s = some final ∧
      (marshalInputsProgram sigma unitWeights)[final.pc]? = some (.indexAdd 1 1 4 16) ∧
      final.indices 1 = i ∧ MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final ∧
      MarshalData initial m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights (i + 1) 0 final.memory ∧
      t ≤ 26 * n + 7 := by
  let reset : MachineState := {s with pc := 18, indices := Function.update s.indices 2 0}
  have heReset : execute (marshalInputsProgram sigma unitWeights) 1 s = some reset := by
    simp [execute, step, hpc, marshalInputsProgram_reset, reset]
  have hConstReset : MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) reset := by
    apply marshalConstants_transport _ _ _ _ _ _ s reset hConst
    · intro r hr
      have hNe : r ≠ 2 := (marshalConstantSlots_distinct r hr).2.1
      simp [reset, hNe]
    · rfl
  have hRowReset : reset.indices 1 = i := by simpa [reset] using hRow
  obtain ⟨ti, loaded, heInner, hpInner, hConstInner, hRowInner, hDataInner, htInner⟩ :=
    marshalInputsProgram_inner_execution sigma unitWeights initial m n sourceL sourceR sourceWeights i reset
      hi rfl (by simp [reset]) ⟨hConstReset, hRowReset, hData⟩ hSourceL hSourceR
  obtain ⟨final, heWeight, hatWeight, hMemory, hIndices, hRegisters⟩ :=
    marshalWeight_in_caller (marshalInputsBeforeWeight sigma) [.halt] (.indexAdd 1 1 4 16)
      unitWeights loaded sourceWeights i
      (by simpa only [(marshalInputs_context_lengths sigma unitWeights).2.1] using hpInner)
      hRowInner hConstInner.eight hConstInner.seven hConstInner.sourceWeights
  rw [← marshalInputsProgram_weight sigma unitWeights] at heWeight hatWeight
  have hConstFinal : MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final := by
    apply marshalConstants_transport _ _ _ _ _ _ loaded final hConstInner
    · intro r hr
      have hNe := marshalConstantSlots_distinct r hr
      exact hIndices r hNe.2.2.1 hNe.2.2.2
    · exact hRegisters 4 (by decide)
  have hDataFinal := marshalData_weight initial loaded.memory m n sourceL sourceR sourceWeights i
    (sigma : ℝ) unitWeights hDataInner hi hSourceWeights
  rw [← hMemory] at hDataFinal
  refine ⟨1 + ti + 5, final, ?_, hatWeight, (hIndices 1 (by decide) (by decide)).trans hRowInner,
    hConstFinal, hDataFinal, by omega⟩
  exact coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heReset heInner) heWeight

theorem marshalInputsProgram_index_writes (sigma : ℚ) (unitWeights : Bool) :
    programIndexWritesBelow (marshalInputsProgram sigma unitWeights) 23 := by
  cases unitWeights <;>
    simp [programIndexWritesBelow, marshalInputsProgram, marshalInputsBeforeWeight,
      marshalInputsPrefix, marshalInputsPairCode, marshalInputsWeightCode, marshalPairProgram,
      marshalWeightProgram, relocateInstruction, Instruction.indexDestination]

/-- Actual complete input marshalling, including both nested loops and weights.
The exact count formula remains meaningful when either dimension is zero. -/
theorem marshalInputsProgram_correct (sigma : ℚ) (unitWeights : Bool)
    (m n sourceL sourceR sourceWeights : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hSL : s.indices 24 = sourceL) (hSR : s.indices 25 = sourceR) (hSW : s.indices 26 = sourceWeights)
    (hSourceL : scaledOutputBase m n ≤ sourceL) (hSourceR : scaledOutputBase m n ≤ sourceR)
    (hSourceWeights : unitWeights = false → scaledOutputBase m n ≤ sourceWeights) :
    ∃ (t : ℕ) (final : MachineState),
      execute (marshalInputsProgram sigma unitWeights) t s = some final ∧
      Halted (marshalInputsProgram sigma unitWeights) final ∧
      MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final ∧
      MarshalData s.memory m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights m 0 final.memory ∧
      (∀ r, 23 ≤ r → final.indices r = s.indices r) ∧ t ≤ m * (26 * n + 9) + 17 := by
  have hBody : ∀ (i : ℕ) (u : MachineState), i < m → u.pc = 16 →
      u.indices 1 = i → u.indices 0 = m → u.indices 4 = 1 →
      MarshalOuterInvariant s.memory m n sourceL sourceR sourceWeights sigma unitWeights i u →
      ∃ (t : ℕ) (v : MachineState),
        execute (marshalInputsProgram sigma unitWeights) t {u with pc := 17} = some v ∧ t ≤ 26 * n + 7 ∧
        (marshalInputsProgram sigma unitWeights)[v.pc]? = some (.indexAdd 1 1 4 16) ∧
        v.indices 1 = i ∧ v.indices 0 = m ∧ v.indices 4 = 1 ∧
        MarshalOuterInvariant s.memory m n sourceL sourceR sourceWeights sigma unitWeights (i + 1)
          (countedLoopBump v 1 4 16) := by
    intro i u hi _ hCounter _ _ hInv
    obtain ⟨t, v, he, hat, hRow, hConst, hData, ht⟩ :=
      marshalInputsProgram_row_execution sigma unitWeights s.memory m n sourceL sourceR sourceWeights i
        {u with pc := 17} hi rfl hCounter
        (marshalConstants_pc m n sourceL sourceR sourceWeights 17 (sigma : ℝ) u hInv.1)
        hInv.2 hSourceL hSourceR hSourceWeights
    exact ⟨t, v, he, ht, hat, hRow, hConst.dimension, hConst.one,
      marshalConstants_bump m n sourceL sourceR sourceWeights (sigma : ℝ) v 1 16 (Or.inl rfl) hConst, hData⟩
  let ready := marshalInputsReady s m n sigma
  have hConstReady := marshalInputsReady_constants s m n sourceL sourceR sourceWeights sigma hm hn hSL hSR hSW
  have hInvReady : MarshalOuterInvariant s.memory m n sourceL sourceR sourceWeights sigma unitWeights 0 ready :=
    ⟨hConstReady, marshalData_initial s.memory m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights⟩
  obtain ⟨t, final, heLoop, hpLoop, hCounter, hLimit, hOne, hFinalInv, htLoop⟩ :=
    countedLoop_execution_at (marshalInputsProgram sigma unitWeights) 1 0 4 16 17 50 m (26 * n + 7)
      (by decide) (by decide) (marshalInputsProgram_outer sigma unitWeights)
      (MarshalOuterInvariant s.memory m n sourceL sourceR sourceWeights sigma unitWeights)
      hBody m 0 ready (by omega) rfl (by simp [ready, marshalInputsReady])
      hConstReady.dimension hConstReady.one hInvReady
  have heAll : execute (marshalInputsProgram sigma unitWeights) (16 + t) s = some final :=
    coordinateExecute_trans _ _ _ _ _ _ (marshalInputsProgram_setup sigma unitWeights s m n hpc hm hn) heLoop
  refine ⟨16 + t, final, heAll, ?_, ?_, hFinalInv.2, ?_, by nlinarith⟩
  · change (marshalInputsProgram sigma unitWeights)[final.pc]? = some .halt
    rw [hpLoop]
    exact marshalInputsProgram_exit sigma unitWeights
  · exact marshalConstants_transport _ _ _ _ _ _ {final with pc := 16} final hFinalInv.1 (fun _ _ => rfl) rfl
  · exact execute_keeps_large_indices _ 23 _ s final (marshalInputsProgram_index_writes sigma unitWeights) heAll

theorem marshalInputs_instruction_bound (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ m * (26 * n + 9) + 17) : t ≤ 52 * n * m := by
  have hM : m ≤ n * m := by nlinarith
  have hOne : 1 ≤ n * m := by nlinarith
  nlinarith


def marshalComplex (sigma : ℚ) (z : ℂ) : ℂ := ⟨z.re, z.im * (sigma : ℝ)⟩

theorem marshalComplex_one (z : ℂ) : marshalComplex 1 z = z := by apply Complex.ext <;> simp [marshalComplex]

theorem marshalComplex_negone (z : ℂ) : marshalComplex (-1) z = star z := by apply Complex.ext <;> simp [marshalComplex]

theorem marshalCoeffAddress_expansion (side : Bool) (destinationL destinationR m i j bit : ℕ) :
    marshalCoeffAddress side destinationL destinationR m i j bit =
      (if side then destinationR else destinationL) + 2 * m * j + 2 * i + bit := by
  unfold marshalCoeffAddress
  ring

/-- Ordinary original arrays: each vector is contiguous and each complex value
is interleaved real/imaginary. Only m,n and raw base pointers are initial index
inputs. Originals are disjoint from the complete working/output region. Unit
weights need no weight array and are materialized by the literal instruction. -/
structure ConventionalSignInputs {m n : ℕ} (unitWeights : Bool) (weights : Fin m → ℝ)
    (left right : Fin m → Fin n → ℂ) (sourceL sourceR sourceWeights : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  coordinates : s.indices 12 = n
  leftBase : s.indices 24 = sourceL
  rightBase : s.indices 25 = sourceR
  weightBase : s.indices 26 = sourceWeights
  clearLeft : scaledOutputBase m n + 2 * n ≤ sourceL
  clearRight : scaledOutputBase m n + 2 * n ≤ sourceR
  clearWeights : unitWeights = false → scaledOutputBase m n + 2 * n ≤ sourceWeights
  weights : ∀ i : Fin m, marshalWeightValue unitWeights s.memory sourceWeights i.val = weights i
  leftWords : ∀ (i : Fin m) (j : Fin n),
    s.memory (sourceL + 2 * (n * i.val + j.val)) = (left i j).re ∧
    s.memory (sourceL + 2 * (n * i.val + j.val) + 1) = (left i j).im
  rightWords : ∀ (i : Fin m) (j : Fin n),
    s.memory (sourceR + 2 * (n * i.val + j.val)) = (right i j).re ∧
    s.memory (sourceR + 2 * (n * i.val + j.val) + 1) = (right i j).im

theorem marshalData_encoded_inputs {m n : ℕ} (sigma : ℚ) (unitWeights : Bool)
    (weights : Fin m → ℝ) (left right : Fin m → Fin n → ℂ) (sourceL sourceR sourceWeights : ℕ)
    (initial final : MachineState)
    (hInput : ConventionalSignInputs unitWeights weights left right sourceL sourceR sourceWeights initial)
    (hConst : MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final)
    (hData : MarshalData initial.memory m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights m 0 final.memory) :
    EncodedSignInputs weights (fun j i => marshalComplex sigma (left i j))
      (fun j i => marshalComplex sigma (right i j)) final := by
  refine ⟨hConst.dimension, hConst.coordinates, ?_, ?_, ?_⟩
  · intro i
    exact (hData.weights i i.isLt).trans (hInput.weights i)
  · intro j i
    have h0 := hData.complete i i.isLt j j.isLt false 0 (by decide)
    have h1 := hData.complete i i.isLt j j.isLt false 1 (by decide)
    simp [marshalCoeffAddress_expansion, marshalInputValue] at h0 h1
    refine ⟨h0.trans (hInput.leftWords i j).1, ?_⟩
    rw [(hInput.leftWords i j).2] at h1
    exact h1
  · intro j i
    have h0 := hData.complete i i.isLt j j.isLt true 0 (by decide)
    have h1 := hData.complete i i.isLt j j.isLt true 1 (by decide)
    simp [marshalCoeffAddress_expansion, marshalInputValue] at h0 h1
    refine ⟨h0.trans (hInput.rightWords i j).1, ?_⟩
    rw [(hInput.rightWords i j).2] at h1
    exact h1

theorem marshalInputs_in_caller (before after : Program) (stop : Instruction) (sigma : ℚ) (unitWeights : Bool)
    (m n sourceL sourceR sourceWeights : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hSL : s.indices 24 = sourceL) (hSR : s.indices 25 = sourceR) (hSW : s.indices 26 = sourceWeights)
    (hSourceL : scaledOutputBase m n ≤ sourceL) (hSourceR : scaledOutputBase m n ≤ sourceR)
    (hSourceWeights : unitWeights = false → scaledOutputBase m n ≤ sourceWeights) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before (marshalInputsProgram sigma unitWeights) after stop) t s = some final ∧
      (embedProgram before (marshalInputsProgram sigma unitWeights) after stop)[final.pc]? = some stop ∧
      MarshalConstants m n sourceL sourceR sourceWeights (sigma : ℝ) final ∧
      MarshalData s.memory m n sourceL sourceR sourceWeights (sigma : ℝ) unitWeights m 0 final.memory ∧
      (∀ r, 23 ≤ r → final.indices r = s.indices r) ∧ t ≤ m * (26 * n + 9) + 17 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, result, he, hh, hConst, hData, hFrame, ht⟩ := marshalInputsProgram_correct sigma unitWeights
    m n sourceL sourceR sourceWeights initial rfl hm hn hSL hSR hSW hSourceL hSourceR hSourceWeights
  have hStart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, hData, hFrame, ht⟩
  · simpa only [hStart] using embedProgram_execute before (marshalInputsProgram sigma unitWeights) after stop t initial result he
  · exact embedProgram_halt_target before (marshalInputsProgram sigma unitWeights) after stop result hh
  · exact marshalConstants_transport _ _ _ _ _ _ result (relocateState before.length result) hConst (fun _ _ => rfl) rfl

/-- Strengthened existing selector interface retaining its original detailed
cost and memory frame. The finite-index certificate is built from that same
actual trace, not from a separately selected vector or an oracle. -/
theorem encodedSignDirections_in_caller_raw {m n : ℕ} (before after : Program) (stop : Instruction)
    (dyadic : Bool) (weights : Fin m → ℝ) (left right : Fin n → Fin m → ℂ) (s : MachineState)
    (hn : 1 ≤ n) (hpc : s.pc = before.length) (hInput : EncodedSignInputs weights left right s)
    (hWeights : ∀ i, 0 ≤ weights i)
    (hLeft : ∀ i, 0 < ∑ j, Complex.normSq (left j i))
    (hRight : ∀ i, 0 < ∑ j, Complex.normSq (right j i)) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (embedProgram before (scaledTwoPassProgram dyadic) after stop) t s = some final ∧
      (embedProgram before (scaledTwoPassProgram dyadic) after stop)[final.pc]? = some stop ∧
      ComputedSignDirections dyadic weights left right final.memory k ∧
      (∀ j, twoPassRightBase m n ≤ j → j < scaledOutputBase m n ∨ scaledOutputBase m n + 2 * n ≤ j →
        final.memory j = s.memory j) ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (972 * m + 168) + 253 * m + 116 + (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  obtain ⟨k, t, final, he, hat, hScaled, hk, hL, hR, hMass, hOutside, hCount, hLimit, hMeta, ht⟩ :=
    scaledTwoPass_in_caller before after stop dyadic m n (finiteWeightExtension weights)
      (finiteCoefficientExtension left) (finiteCoefficientExtension right) s hpc
      hInput.dimension hInput.coordinates hn
      (by intro i hi; simpa [finiteWeightExtension, hi] using hInput.weights ⟨i, hi⟩)
      (by intro i hi; simpa [finiteWeightExtension, hi] using hWeights ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hLeft ⟨i, hi⟩)
      (by intro i hi; simpa [range_sum_eq_fin_sum, finiteCoefficientExtension, hi] using hRight ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.left ⟨j, hj⟩ ⟨i, hi⟩)
      (by intro j hj i hi; simpa [finiteCoefficientExtension, hj, hi] using hInput.right ⟨j, hj⟩ ⟨i, hi⟩)
  have hBounds := storedScaledPair_direction_bounds dyadic m n k final.memory hn hk hScaled hL hR
  refine ⟨k, t, final, he, hat, ⟨hk, hScaled, hL, hR, hBounds.1, hBounds.2.1, hBounds.2.2, ?_⟩,
    hOutside, hMeta, ht⟩
  simpa only [storedTwoPassMass, range_sum_eq_fin_sum, finiteWeightExtension,
    finiteCoefficientExtension, Fin.isLt, ↓reduceDIte] using hMass

def marshalledDirectionsPrefix (sigma : ℚ) (unitWeights : Bool) : Program :=
  (marshalInputsProgram sigma unitWeights).map (relocateInstruction 0 (coordinateJump 51))

def marshalledDirectionsProgram (sigma : ℚ) (unitWeights dyadic : Bool) : Program :=
  marshalledDirectionsPrefix sigma unitWeights ++ (scaledTwoPassProgram dyadic).map (relocateInstruction 51 .halt)

theorem marshalledDirections_context_lengths (sigma : ℚ) (unitWeights dyadic : Bool) :
    (marshalledDirectionsPrefix sigma unitWeights).length = 51 ∧
      (marshalledDirectionsProgram sigma unitWeights dyadic).length = 1524 + 2 * outputNormalizerLength dyadic := by
  simp [marshalledDirectionsPrefix, marshalledDirectionsProgram,
    (marshalInputs_context_lengths sigma unitWeights).2.2, (scaledTwoPass_context_lengths dyadic).2]
  omega

theorem marshalledDirectionsProgram_prepare (sigma : ℚ) (unitWeights dyadic : Bool) :
    marshalledDirectionsProgram sigma unitWeights dyadic = embedProgram [] (marshalInputsProgram sigma unitWeights)
      ((scaledTwoPassProgram dyadic).map (relocateInstruction 51 .halt)) (coordinateJump 51) := by
  simp only [marshalledDirectionsProgram, marshalledDirectionsPrefix, embedProgram, List.length_nil, List.nil_append]

theorem marshalledDirectionsProgram_select (sigma : ℚ) (unitWeights dyadic : Bool) :
    marshalledDirectionsProgram sigma unitWeights dyadic =
      embedProgram (marshalledDirectionsPrefix sigma unitWeights) (scaledTwoPassProgram dyadic) [] .halt := by
  simp only [marshalledDirectionsProgram, embedProgram,
    (marshalledDirections_context_lengths sigma unitWeights dyadic).1, List.append_nil]

/-- Complete charged preparation and selection, starting from ordinary
label-major original arrays. The output and its retention certificate refer to
this very execution's memory. Every original high-memory word is preserved. -/
theorem marshalledDirectionsProgram_correct {m n : ℕ} (sigma : ℚ) (unitWeights dyadic : Bool)
    (weights : Fin m → ℝ) (left right : Fin m → Fin n → ℂ) (sourceL sourceR sourceWeights : ℕ)
    (s : MachineState) (hn : 1 ≤ n) (hpc : s.pc = 0)
    (hInput : ConventionalSignInputs unitWeights weights left right sourceL sourceR sourceWeights s)
    (hWeights : ∀ i, 0 ≤ weights i)
    (hLeft : ∀ i, 0 < ∑ j, Complex.normSq (marshalComplex sigma (left i j)))
    (hRight : ∀ i, 0 < ∑ j, Complex.normSq (marshalComplex sigma (right i j))) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (marshalledDirectionsProgram sigma unitWeights dyadic) t s = some final ∧
      Halted (marshalledDirectionsProgram sigma unitWeights dyadic) final ∧
      ComputedSignDirections dyadic weights (fun j i => marshalComplex sigma (left i j))
        (fun j i => marshalComplex sigma (right i j)) final.memory k ∧
      (∀ j, scaledOutputBase m n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      t ≤ m * (26 * n + 9) + 18 + n * (972 * m + 168) + 253 * m + 116 +
        (if dyadic then 56 * n + 18 else 14 * n + 36) := by
  obtain ⟨tp, prepared, hePrep, hatPrep, hConst, hData, hFramePrep, htPrep⟩ :=
    marshalInputs_in_caller [] ((scaledTwoPassProgram dyadic).map (relocateInstruction 51 .halt))
      (coordinateJump 51) sigma unitWeights m n sourceL sourceR sourceWeights s hpc
      hInput.dimension hInput.coordinates hInput.leftBase hInput.rightBase hInput.weightBase
      (by have := hInput.clearLeft; omega) (by have := hInput.clearRight; omega)
      (fun hFalse => by have := hInput.clearWeights hFalse; omega)
  rw [← marshalledDirectionsProgram_prepare sigma unitWeights dyadic] at hePrep hatPrep
  let ready : MachineState := {prepared with pc := 51}
  have heJump : execute (marshalledDirectionsProgram sigma unitWeights dyadic) 1 prepared = some ready :=
    coordinateJump_execution _ prepared 51 hatPrep
  have hEncoded := marshalData_encoded_inputs sigma unitWeights weights left right
    sourceL sourceR sourceWeights s prepared hInput hConst hData
  have hEncodedReady : EncodedSignInputs weights (fun j i => marshalComplex sigma (left i j))
      (fun j i => marshalComplex sigma (right i j)) ready := by
    exact ⟨hEncoded.dimension, hEncoded.coordinates, hEncoded.weights, hEncoded.left, hEncoded.right⟩
  obtain ⟨k, ts, final, heSelect, hatSelect, hCertificate, hOutside, hFrameSelect, htSelect⟩ :=
    encodedSignDirections_in_caller_raw (marshalledDirectionsPrefix sigma unitWeights) [] .halt
      dyadic weights (fun j i => marshalComplex sigma (left i j))
      (fun j i => marshalComplex sigma (right i j)) ready hn
      (by simp only [ready, (marshalledDirections_context_lengths sigma unitWeights dyadic).1])
      hEncodedReady hWeights hLeft hRight
  rw [← marshalledDirectionsProgram_select sigma unitWeights dyadic] at heSelect hatSelect
  refine ⟨k, tp + 1 + ts, final, ?_, hatSelect, hCertificate, ?_, ?_, by omega⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ hePrep heJump) heSelect
  · intro j hj
    have hBase : twoPassRightBase m n ≤ j := by
      have : scaledOutputBase m n = twoPassRightBase m n + 2 * m * n := rfl
      omega
    exact (hOutside j hBase (Or.inr hj)).trans (hData.outside j (by omega))
  · intro r hr
    exact (hFrameSelect r hr).trans (hFramePrep r (by omega))

theorem marshalledDirections_instruction_bound (dyadic : Bool) (m n t : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ m * (26 * n + 9) + 18 + n * (972 * m + 168) + 253 * m + 116 +
      (if dyadic then 56 * n + 18 else 14 * n + 36)) : t ≤ 1700 * n * m := by
  have hN : n ≤ n * m := by nlinarith
  have hM : m ≤ n * m := by nlinarith
  have hOne : 1 ≤ n * m := by nlinarith
  cases dyadic <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> nlinarith

theorem marshalledDirections_instruction_bound_square (dyadic : Bool) (m n t : ℕ)
    (hn : 1 ≤ n) (hmn : m ≤ n)
    (ht : t ≤ m * (26 * n + 9) + 18 + n * (972 * m + 168) + 253 * m + 116 +
      (if dyadic then 56 * n + 18 else 14 * n + 36)) : t ≤ 1700 * n ^ 2 := by
  have hProd : n * m ≤ n ^ 2 := by nlinarith
  have hN : n ≤ n ^ 2 := by nlinarith
  have hM : m ≤ n ^ 2 := by omega
  have hOne : 1 ≤ n ^ 2 := by nlinarith
  cases dyadic <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;> nlinarith
/-- Exact-vector Lemma 2.2 endpoint from the conventionally stored supplied
basis and inverse, including the actual transposition/copy and weight setup. -/
theorem marshalled_exact_sign_directions {n : ℕ} (hn : 1 ≤ n)
    (X W : CMatrix n) (hWX : W * X = 1) (weights : Fin n → ℝ)
    (hWeights : ∀ i, 0 ≤ weights i) (sourceL sourceR sourceWeights : ℕ)
    (s : MachineState) (hpc : s.pc = 0)
    (hInput : ConventionalSignInputs false weights (fun i j => W i j) (fun i j => X j i)
      sourceL sourceR sourceWeights s) :
    ∃ (t : ℕ) (final : MachineState),
      execute (marshalledDirectionsProgram 1 false false) t s = some final ∧
      Halted (marshalledDirectionsProgram 1 false false) final ∧
      (∀ j : Fin n,
        (storedOutputDirection n final.memory (scaledOutputBase n n) j = 1 / (n : ℂ) ∨
          storedOutputDirection n final.memory (scaledOutputBase n n) j = -(1 / (n : ℂ))) ∧
        (storedOutputDirection n final.memory (scaledOutputBase n n + n) j = 1 / (n : ℂ) ∨
          storedOutputDirection n final.memory (scaledOutputBase n n + n) j = -(1 / (n : ℂ)))) ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n)‖ ≤ 1 ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n + n)‖ ≤ 1 ∧
      ((∑ i, weights i) / 25 ≤ ∑ i, if ‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2) ≤
        ‖projectorOverlap (basisProjector X W i)
          (storedOutputDirection n final.memory (scaledOutputBase n n))
          (storedOutputDirection n final.memory (scaledOutputBase n n + n))‖ then weights i else 0) ∧
      (∀ j, scaledOutputBase n n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧ t ≤ 1700 * n ^ 2 := by
  obtain ⟨k, t, final, he, hh, hRaw, hOutside, hMeta, ht⟩ :=
    marshalledDirectionsProgram_correct 1 false false weights (fun i j => W i j) (fun i j => X j i)
      sourceL sourceR sourceWeights s hn hpc hInput hWeights
      (fun i => by simpa [marshalComplex_one, signEnergy, leftSignCoefficients, List.sum_ofFn] using
        (basis_sign_energies_pos X W hWX i).1)
      (fun i => by simpa [marshalComplex_one, signEnergy, rightSignCoefficients, List.sum_ofFn] using
        (basis_sign_energies_pos X W hWX i).2)
  have h : ComputedSignDirections false weights (fun j i => W i j) (fun j i => X j i) final.memory k := by
    simpa only [marshalComplex_one] using hRaw
  refine ⟨t, final, he, hh, h.entries, h.normLeft, h.normRight, ?_, hOutside, hMeta,
    marshalledDirections_instruction_bound_square false n n t hn le_rfl ht⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases hGood : exactStoredGood X W final.memory i
  · have hOverlap := computed_exact_projector_overlap hn X W weights final.memory k h i hGood
    simp only [exactStoredGood] at hGood
    simp [hGood, hOverlap]
  · simp only [exactStoredGood] at hGood
    simp only [ite_eq_right hGood]
    split_ifs <;> first | exact hWeights i | exact le_rfl

/-- Transfer the existing observed-vector margins to any actual-memory
selection certificate. The output is fixed before all admissible true families. -/
theorem computed_sign_directions_observed {m n : ℕ} (hn : 1 ≤ n)
    (left right : Fin m → EuclideanSpace ℂ (Fin n)) (memory : ℕ → ℝ) (k : ℕ)
    (hLeft : ∀ i, 0 < signEnergy (observedSignCoefficients left) i)
    (hRight : ∀ i, 0 < signEnergy (observedSignCoefficients right) i)
    (h : ComputedSignDirections true (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) memory k) :
    ObservedProgramDirections left right memory k := by
  classical
  refine ⟨h.witness, h.entries, h.normLeft, h.normRight, ?_⟩
  intro actualL actualR hUnitL hUnitR hPhaseL hPhaseR
  have hOutputL : storedOutputDirection n memory (scaledOutputBase m n) =
      scaledListSignDirection (storedMemorySignList n memory (twoPassLeftBase m n))
        (2 * (2 ^ k : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      storedScaledPair_left_eq_list m n (2 * 2 ^ k) memory h.scaled h.leftSigns
  have hOutputR : storedOutputDirection n memory (scaledOutputBase m n + n) =
      scaledListSignDirection (storedMemorySignList n memory (outerSignBase m n))
        (2 * (2 ^ k : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      storedScaledPair_right_eq_list m n (2 * 2 ^ k) memory h.scaled h.rightSigns
  have hMass : (m : ℝ) / 25 ≤ ∑ i : Fin m, if
      observedStoredGood left memory (twoPassLeftBase m n) i ∧
        observedStoredGood right memory (outerSignBase m n) i then (1 : ℝ) else 0 := by
    simpa [observedStoredGood] using h.retained
  refine hMass.trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases hGood : observedStoredGood left memory (twoPassLeftBase m n) i ∧
      observedStoredGood right memory (outerSignBase m n) i
  · obtain ⟨θL, hThetaL, hCloseL⟩ := hPhaseL i
    obtain ⟨θR, hThetaR, hCloseR⟩ := hPhaseR i
    have hOverlapL := stored_observed_actual_overlap hn left memory (twoPassLeftBase m n)
      (scaledOutputBase m n) k h.witness h.leftSigns hOutputL i (actualL i) θL
      (hUnitL i) hThetaL hCloseL (hLeft i) hGood.1
    have hOverlapR := stored_observed_actual_overlap hn right memory (outerSignBase m n)
      (scaledOutputBase m n + n) k h.witness h.rightSigns hOutputR i (actualR i) θR
      (hUnitR i) hThetaR hCloseR (hRight i) hGood.2
    simp only [ite_eq_left hGood, ite_eq_left (And.intro hOverlapL hOverlapR)]
    exact le_rfl
  · simp only [ite_eq_right hGood]
    split_ifs <;> norm_num

/-- Observed-vector Lemma 2.2 endpoint from ordinary interleaved observations.
Conjugation, unit-weight literals, least dyadic scale, and both normalized
outputs are executed. The positive-population bound is O(n*m); m=0 retains
its valid separate O(n^2) bound and the general detailed bound above. -/
theorem marshalled_observed_sign_directions {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n)
    (left right : Fin m → EuclideanSpace ℂ (Fin n)) (sourceL sourceR sourceWeights : ℕ)
    (s : MachineState) (hpc : s.pc = 0)
    (hInput : ConventionalSignInputs true (fun _ : Fin m => (1 : ℝ))
      (fun i j => left i j) (fun i j => right i j) sourceL sourceR sourceWeights s)
    (hLeft : ∀ i, 0 < signEnergy (observedSignCoefficients left) i)
    (hRight : ∀ i, 0 < signEnergy (observedSignCoefficients right) i) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (marshalledDirectionsProgram (-1) true true) t s = some final ∧
      Halted (marshalledDirectionsProgram (-1) true true) final ∧
      ObservedProgramDirections left right final.memory k ∧
      (∀ j, scaledOutputBase m n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      (1 ≤ m → t ≤ 1700 * n * m) ∧ t ≤ 1700 * n ^ 2 := by
  obtain ⟨k, t, final, he, hh, hRaw, hOutside, hMeta, ht⟩ :=
    marshalledDirectionsProgram_correct (-1) true true (fun _ : Fin m => (1 : ℝ))
      (fun i j => left i j) (fun i j => right i j) sourceL sourceR sourceWeights s hn hpc hInput
      (fun _ => by norm_num)
      (fun i => by simpa [marshalComplex_negone, signEnergy, observedSignCoefficients, List.sum_ofFn] using hLeft i)
      (fun i => by simpa [marshalComplex_negone, signEnergy, observedSignCoefficients, List.sum_ofFn] using hRight i)
  have h : ComputedSignDirections true (fun _ : Fin m => (1 : ℝ))
      (fun j i => star (left i j)) (fun j i => star (right i j)) final.memory k := by
    simpa only [marshalComplex_negone] using hRaw
  exact ⟨k, t, final, he, hh, computed_sign_directions_observed hn left right final.memory k hLeft hRight h,
    hOutside, hMeta, (fun hm => marshalledDirections_instruction_bound true m n t hm hn ht),
    marshalledDirections_instruction_bound_square true m n t hn hmn ht⟩

/-- Nonzero observed energies follow from the source's accuracy assumption.
The unknown phases and true families are proof parameters, never program data. -/
theorem marshalled_observed_sign_directions_from_accuracy {m n : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) (left right actualL actualR : Fin m → EuclideanSpace ℂ (Fin n))
    (hUnitL : ∀ i, ‖actualL i‖ = 1) (hUnitR : ∀ i, ‖actualR i‖ = 1)
    (hPhaseL : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (hPhaseR : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (sourceL sourceR sourceWeights : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hInput : ConventionalSignInputs true (fun _ : Fin m => (1 : ℝ))
      (fun i j => left i j) (fun i j => right i j) sourceL sourceR sourceWeights s) :
    ∃ (k t : ℕ) (final : MachineState),
      execute (marshalledDirectionsProgram (-1) true true) t s = some final ∧
      Halted (marshalledDirectionsProgram (-1) true true) final ∧
      ObservedProgramDirections left right final.memory k ∧
      (∀ j, scaledOutputBase m n + 2 * n ≤ j → final.memory j = s.memory j) ∧
      (∀ r, 24 ≤ r → final.indices r = s.indices r) ∧
      (1 ≤ m → t ≤ 1700 * n * m) ∧ t ≤ 1700 * n ^ 2 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSmall : (1 / (100 * (n : ℝ) ^ 2) : ℝ) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * (n : ℝ) ^ 2)).mpr
    nlinarith
  apply marshalled_observed_sign_directions hn hmn left right sourceL sourceR sourceWeights s hpc hInput
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseL i
    exact observed_sign_energy_pos_from_phase left i (actualL i) θ _ (hUnitL i) hTheta hClose hSmall
  · intro i
    obtain ⟨θ, hTheta, hClose⟩ := hPhaseR i
    exact observed_sign_energy_pos_from_phase right i (actualR i) θ _ (hUnitR i) hTheta hClose hSmall
theorem marshalledDirectionsProgram_exact_length :
    (marshalledDirectionsProgram 1 false false).length = 1556 := by
  simpa [outputNormalizerLength] using (marshalledDirections_context_lengths 1 false false).2

theorem marshalledDirectionsProgram_observed_length :
    (marshalledDirectionsProgram (-1) true true).length = 1576 := by
  simpa [outputNormalizerLength] using (marshalledDirections_context_lengths (-1) true true).2

end DeterministicSpectralRegularisation

/-! Constructed disjoint finite-fiber charts and proper-map nearby-sheet exhaustion. -/

noncomputable section

namespace NLAProperFiberCharts

open Set

theorem closedMap_nearby_preimage_subset {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : IsClosedMap f) (y : Y) (U : Set E) (hU : IsOpen U)
    (hFiber : f ⁻¹' {y} ⊆ U) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ, (hf _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨e, he, hfy⟩
    exact he (hFiber (by simpa only [mem_preimage, mem_singleton_iff] using hfy))
  · intro e he
    by_contra hn
    exact he ⟨e, hn, rfl⟩

theorem properMap_nearby_preimage_subset {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : IsProperMap f) (y : Y) (U : Set E) (hU : IsOpen U)
    (hFiber : f ⁻¹' {y} ⊆ U) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ U :=
  closedMap_nearby_preimage_subset f hf.isClosedMap y U hU hFiber

def strictCell {E : Type*} [MetricSpace E] (C : Set E) (c : E) : Set E :=
  {z | ∀ d ∈ C, d ≠ c → dist z c < dist z d}

theorem strictCell_open {E : Type*} [MetricSpace E] (C : Set E) (hC : C.Finite) (c : E) :
    IsOpen (strictCell C c) := by
  classical
  have hEq : strictCell C c = ⋂ d ∈ C, {z | d = c ∨ dist z c < dist z d} := by
    ext z
    simp only [strictCell, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hz d hd
      by_cases he : d = c
      · exact Or.inl he
      · exact Or.inr (hz d hd he)
    · intro hz d hd he
      exact (hz d hd).resolve_left he
  rw [hEq]
  apply hC.isOpen_biInter
  intro d _
  by_cases he : d = c
  · simp only [he, true_or, setOf_true]
    exact isOpen_univ
  · simpa only [he, false_or, id_eq] using
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

theorem strictCell_self_mem {E : Type*} [MetricSpace E] (C : Set E) (c : E) : c ∈ strictCell C c := by
  intro d _ he
  simpa only [dist_self] using dist_pos.mpr (Ne.symm he)

theorem strictCell_pairwise_disjoint {E : Type*} [MetricSpace E] (C : Set E)
    (c d : E) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) :
    Disjoint (strictCell C c) (strictCell C d) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact (lt_asymm (hz d hd (Ne.symm hcd)) (hw c hc hcd))

def disjointChart {E : Type*} [MetricSpace E] (C : Set E) (U : E → Set E) (c : E) : Set E :=
  U c ∩ strictCell C c

theorem disjointChart_open {E : Type*} [MetricSpace E] (C : Set E) (hC : C.Finite)
    (U : E → Set E) (c : E) (hU : IsOpen (U c)) : IsOpen (disjointChart C U c) :=
  hU.inter (strictCell_open C hC c)

theorem disjointChart_self_mem {E : Type*} [MetricSpace E] (C : Set E)
    (U : E → Set E) (c : E) (hc : c ∈ U c) : c ∈ disjointChart C U c :=
  ⟨hc, strictCell_self_mem C c⟩

theorem disjointChart_subset {E : Type*} [MetricSpace E] (C : Set E)
    (U : E → Set E) (c : E) : disjointChart C U c ⊆ U c := inter_subset_left

theorem disjointChart_pairwise_disjoint {E : Type*} [MetricSpace E] (C : Set E)
    (U : E → Set E) (c d : E) (hc : c ∈ C) (hd : d ∈ C) (hcd : c ≠ d) :
    Disjoint (disjointChart C U c) (disjointChart C U d) :=
  (strictCell_pairwise_disjoint C c d hc hd hcd).mono inter_subset_right inter_subset_right

/-- Properness/closedness prevents unaccounted sheets from appearing nearby.
The local chart neighborhoods are shrunk to actual disjoint open sets. -/
theorem closedMap_finite_chart_exhaustion {E Y : Type*} [MetricSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : IsClosedMap f) (y : Y) (C : Set E) (hC : C.Finite)
    (hFiber : f ⁻¹' {y} = C) (U : E → Set E)
    (hU : ∀ c ∈ C, IsOpen (U c)) (hCenters : ∀ c ∈ C, c ∈ U c) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ e : E, f e ∈ W → ∃! c : C, e ∈ disjointChart C U c.val := by
  let V := ⋃ c ∈ C, disjointChart C U c
  have hV : IsOpen V := isOpen_iUnion (fun c => isOpen_iUnion (fun hc =>
    disjointChart_open C hC U c (hU c hc)))
  have hCover : f ⁻¹' {y} ⊆ V := by
    rw [hFiber]
    intro c hc
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, disjointChart_self_mem C U c (hCenters c hc)⟩⟩
  obtain ⟨W, hWo, hy, hWV⟩ := closedMap_nearby_preimage_subset f hf y V hV hCover
  refine ⟨W, hWo, hy, ?_⟩
  intro e he
  obtain ⟨c, hcV⟩ := Set.mem_iUnion.mp (hWV he)
  obtain ⟨hc, hcE⟩ := Set.mem_iUnion.mp hcV
  refine ⟨⟨c, hc⟩, hcE, ?_⟩
  intro d hdE
  apply Subtype.ext
  by_contra hdc
  exact (Set.disjoint_left.mp (disjointChart_pairwise_disjoint C U d.val c d.property hc hdc)) hdE hcE

theorem properMap_finite_chart_exhaustion {E Y : Type*} [MetricSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : IsProperMap f) (y : Y) (C : Set E) (hC : C.Finite)
    (hFiber : f ⁻¹' {y} = C) (U : E → Set E)
    (hU : ∀ c ∈ C, IsOpen (U c)) (hCenters : ∀ c ∈ C, c ∈ U c) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ e : E, f e ∈ W → ∃! c : C, e ∈ disjointChart C U c.val :=
  closedMap_finite_chart_exhaustion f hf.isClosedMap y C hC hFiber U hU hCenters

end NLAProperFiberCharts

end

/-! Constructed finite-puncture slit-strip atlas with separated heights and basepoint. -/

noncomputable section

namespace NLAPuncturedPlaneAtlas

open Set NLASlitPlane NLAGenericPlaneCoordinates NLASlitStripCover

theorem image_heights_injective (C : Set ℂ) (h : ℂ → ℂ)
    (hHeights : Set.InjOn (fun z : ℂ => (h z).im) C) : Set.InjOn Complex.im (h '' C) := by
  rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ hEq
  exact congrArg h (hHeights hc hd hEq)

theorem image_basepoint_mem_slit (C : Set ℂ) (b : ℂ) (hb : b ∉ C) (h : ℂ → ℂ)
    (hHeights : Set.InjOn (fun z : ℂ => (h z).im) (insert b C)) : h b ∈ slitPlane (h '' C) := by
  rintro x ⟨c, hc, rfl⟩ hEqual
  have hbc := hHeights (Set.mem_insert b C) (Set.mem_insert_of_mem b hc) hEqual
  exact False.elim (hb (hbc.symm ▸ hc))

/-- Construct the full cut/strip atlas from an actual finite puncture set and
a genuine unpunctured basepoint. All coordinate and width witnesses are derived. -/
theorem exists_actual_cut_atlas (C : Set ℂ) (hC : C.Finite) (b : ℂ) (hb : b ∉ C) :
    ∃ t ε : ℝ, 0 < t ∧ t < 1 ∧ 0 < ε ∧
      (let D := shearHomeomorph t '' C
       D.Finite ∧ shearHomeomorph t b ∈ slitPlane D ∧ heightsSeparated D ε ∧
       Dᶜ = slitPlane D ∪ ⋃ c ∈ D, strip c ε) ∧
      (∀ c ∈ shearHomeomorph t '' C, IsOpen (strip c ε) ∧ ContractibleSpace (strip c ε)) ∧
      (∀ c ∈ shearHomeomorph t '' C,
        slitPlane (shearHomeomorph t '' C) ∩ strip c ε = lowerSide c ε ∪ upperSide c ε ∧
        ContractibleSpace (lowerSide c ε) ∧ ContractibleSpace (upperSide c ε) ∧
        (lowerSide c ε).Nonempty ∧ (upperSide c ε).Nonempty) ∧
      (∀ c ∈ shearHomeomorph t '' C, ∀ d ∈ shearHomeomorph t '' C, c ≠ d →
        Disjoint (strip c ε) (strip d ε)) := by
  obtain ⟨t, ht0, ht1, hHeights⟩ := finite_heights_separable_with_basepoint C hC b
  have hFinite : (shearHomeomorph t '' C).Finite := hC.image _
  have hImageHeights : Set.InjOn Complex.im (shearHomeomorph t '' C) :=
    image_heights_injective C _ (hHeights.mono (Set.subset_insert b C))
  obtain ⟨ε, hε, hSep⟩ := exists_separated_width _ hFinite hImageHeights
  refine ⟨t, ε, ht0, ht1, hε, ?_, ?_, ?_, ?_⟩
  · exact ⟨hFinite, image_basepoint_mem_slit C b hb _ hHeights, hSep, slit_strip_cover _ ε hε hSep⟩
  · intro c _
    exact ⟨strip_open c ε, strip_contractible c ε hε⟩
  · intro c hc
    exact ⟨slit_strip_intersection _ ε hε hSep c hc, lowerSide_contractible c ε hε,
      upperSide_contractible c ε hε, lowerSide_nonempty c ε hε, upperSide_nonempty c ε hε⟩
  · intro c hc d hd hcd
    exact strip_pairwise_disjoint _ ε hSep c d hc hd hcd

end NLAPuncturedPlaneAtlas

end

