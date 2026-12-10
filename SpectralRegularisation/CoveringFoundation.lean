/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license; see LICENSE.
AI-assisted development by OpenAI Codex. See formalization.yaml.
-/
module

public import SpectralRegularisation.AnalyticFoundation

@[expose] public section

/-! Actual complex exponential universal cover and round-loop generator of the punctured plane. -/

noncomputable section

namespace NLAComplexLoopGenerator

open NLAPowerMapMonodromy

def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def roundLoop (a : NonzeroComplex) : Path a a where
  toFun t := ⟨a.val * Complex.exp (turn t.val), mul_ne_zero a.property (Complex.exp_ne_zero _)⟩
  continuous_toFun := by dsimp [turn]; fun_prop
  source' := by apply Subtype.ext; simp [turn]
  target' := by apply Subtype.ext; simp [turn, Complex.exp_two_pi_mul_I]

def roundClass (a : NonzeroComplex) : FundamentalGroup NonzeroComplex a :=
  FundamentalGroup.fromPath (.mk (roundLoop a))

def roundLift (a : NonzeroComplex) : C(unitInterval, ℂ) :=
  ⟨fun t => Complex.log a.val + turn t.val, by dsimp [turn]; fun_prop⟩

theorem roundLift_lifts (a : NonzeroComplex) :
    (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : NonzeroComplex)) ∘ roundLift a = roundLoop a := by
  funext t
  apply Subtype.ext
  change Complex.exp (Complex.log a.val + turn t.val) = a.val * Complex.exp (turn t.val)
  rw [Complex.exp_add, Complex.exp_log a.property]

theorem roundLift_zero (a : NonzeroComplex) : roundLift a 0 = Complex.log a.val := by
  simp [roundLift, turn]

theorem roundLift_one (a : NonzeroComplex) : roundLift a 1 = Complex.log a.val + period := by
  simp [roundLift, turn, period]

def logarithmFiber (a : NonzeroComplex) :
    (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : NonzeroComplex)) ⁻¹' {a} :=
  ⟨Complex.log a.val, Subtype.ext (Complex.exp_log a.property)⟩

def puncturedLoopIso (a : NonzeroComplex) :
    FundamentalGroup NonzeroComplex a ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := a) (logarithmFiber a)).trans
    (MulOpposite.opMulEquiv.symm.trans (AddSubgroup.zmultiplesEquivInt period_ne_zero).toMultiplicative)

theorem puncturedLoopIso_roundClass (a : NonzeroComplex) :
    puncturedLoopIso a (roundClass a) = Multiplicative.ofAdd (1 : ℤ) := by
  let g : Multiplicative (AddSubgroup.zmultiples period) :=
    Multiplicative.ofAdd ⟨(1 : ℤ) • period, ⟨1, rfl⟩⟩
  have h : Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := a)
      (logarithmFiber a) (roundClass a) = MulOpposite.op g := by
    apply Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := roundLift a) (roundLift_lifts a) (roundLift_zero a)
    change roundLift a 1 = (1 : ℤ) • period + Complex.log a.val
    rw [roundLift_one]
    simp [add_comm]
  simp only [puncturedLoopIso, MulEquiv.trans_apply, h]
  change Multiplicative.ofAdd ((AddSubgroup.zmultiplesEquivInt period_ne_zero)
    ⟨(1 : ℤ) • period, AddSubgroup.zsmul_mem_zmultiples period 1⟩) = Multiplicative.ofAdd (1 : ℤ)
  exact congrArg Multiplicative.ofAdd (AddSubgroup.zmultiplesEquivInt_apply_zsmul period_ne_zero 1)

/-- Every actual loop class is an integer power of the actual positive round
loop, with no generator hypothesis. -/
theorem roundClass_generates (a : NonzeroComplex) (γ : FundamentalGroup NonzeroComplex a) :
    ∃ k : ℤ, roundClass a ^ k = γ := by
  refine ⟨(puncturedLoopIso a γ).toAdd, ?_⟩
  apply (puncturedLoopIso a).injective
  rw [map_zpow, puncturedLoopIso_roundClass]
  simp only [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]

theorem covering_round_monodromy_transitive {E : Type*} [TopologicalSpace E]
    [PathConnectedSpace E] (f : E → NonzeroComplex) (hf : IsCoveringMap f)
    (a : NonzeroComplex) (u v : f ⁻¹' {a}) :
    ∃ k : ℤ, (hf.monodromyPerm a (roundClass a) ^ k) u = v := by
  obtain ⟨γ, hγ⟩ := NLAComponentMonodromy.covering_monodromy_transitive hf a u v
  obtain ⟨k, hk⟩ := roundClass_generates a γ
  refine ⟨k, ?_⟩
  rw [← map_zpow, hk]
  exact hγ

end NLAComplexLoopGenerator

end

/-! Actual small one-slit disk and its two nonempty contractible strip overlap sides. -/

noncomputable section

namespace NLALocalSlitDisk

open Set NLASlitPlane NLASlitStripCover

def leftPoint (c : ℂ) (r : ℝ) : ℂ := c - ((r / 2 : ℝ) : ℂ)

def oneSlitDisk (c : ℂ) (r : ℝ) : Set ℂ := Metric.ball c r ∩ slitPlane {c}

theorem leftPoint_mem (c : ℂ) (r : ℝ) (hr : 0 < r) : leftPoint c r ∈ oneSlitDisk c r := by
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    have hDiff : leftPoint c r - c = -((r / 2 : ℝ) : ℂ) := by dsimp [leftPoint]; ring
    rw [hDiff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  · intro d hd _
    have he : d = c := Set.mem_singleton_iff.mp hd
    subst d
    simp only [leftPoint, Complex.sub_re, Complex.ofReal_re]
    linarith

/-- A small disk with its own rightward radial slit is actually star-convex
about a point to the left of the puncture. No assertion is made for arbitrary
intersections of a global slit plane and a disk. -/
theorem oneSlitDisk_starConvex (c : ℂ) (r : ℝ) (hr : 0 < r) :
    StarConvex ℝ (leftPoint c r) (oneSlitDisk c r) := by
  intro z hz a b ha hb hab
  refine ⟨(convex_ball c r) (leftPoint_mem c r hr).1 hz.1 ha hb hab, ?_⟩
  intro d hd hImaginary
  have he : d = c := Set.mem_singleton_iff.mp hd
  subst d
  have hpIm : (leftPoint c r).im = c.im := by simp [leftPoint]
  have hpRe : (leftPoint c r).re < c.re := by simp only [leftPoint, Complex.sub_re, Complex.ofReal_re]; linarith
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa only [ha1, hb0, one_smul, zero_smul, add_zero] using hpRe
  · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hImag : a * c.im + b * z.im = c.im := by
      simpa only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hpIm] using hImaginary
    have hSame : a * c.im + b * c.im = c.im := by rw [← add_mul, hab, one_mul]
    have hProduct : b * (z.im - c.im) = 0 := by nlinarith
    have hzIm : z.im = c.im := sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left hb0)
    have hzRe : z.re < c.re := hz.2 c (by simp) hzIm
    have hA := mul_le_mul_of_nonneg_left hpRe.le ha
    have hB := mul_lt_mul_of_pos_left hzRe hbPos
    have hTotal : a * c.re + b * c.re = c.re := by rw [← add_mul, hab, one_mul]
    have hRe : a * (leftPoint c r).re + b * z.re < c.re := by linarith
    simpa only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hRe

theorem oneSlitDisk_contractible (c : ℂ) (r : ℝ) (hr : 0 < r) :
    ContractibleSpace (oneSlitDisk c r) :=
  (oneSlitDisk_starConvex c r hr).contractibleSpace ⟨leftPoint c r, leftPoint_mem c r hr⟩

theorem small_ball_slit_eq (C : Set ℂ) (ε r : ℝ) (hε : 0 < ε) (hrε : r ≤ ε)
    (hSep : heightsSeparated C ε) (c : ℂ) (hc : c ∈ C) :
    Metric.ball c r ∩ slitPlane C = oneSlitDisk c r := by
  ext z
  constructor
  · rintro ⟨hz, hSlit⟩
    refine ⟨hz, ?_⟩
    intro d hd hIm
    have he : d = c := Set.mem_singleton_iff.mp hd
    subst d
    exact hSlit c hc hIm
  · rintro ⟨hz, hSlit⟩
    refine ⟨hz, ?_⟩
    intro d hd hIm
    by_cases hdc : d = c
    · subst d
      exact hSlit c (by simp) hIm
    · have hGap := hSep c hc d hd (Ne.symm hdc)
      have hNear : ‖z - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
      have hCoordinate := Complex.abs_im_le_norm (z - c)
      have hClose : |c.im - d.im| < r := by
        simpa only [Complex.sub_im, hIm, abs_sub_comm] using hCoordinate.trans_lt hNear
      exfalso
      linarith

theorem small_ball_global_slit_contractible (C : Set ℂ) (ε r : ℝ) (hε : 0 < ε)
    (hr : 0 < r) (hrε : r ≤ ε) (hSep : heightsSeparated C ε) (c : ℂ) (hc : c ∈ C) :
    ContractibleSpace ↥(Metric.ball c r ∩ slitPlane C) := by
  rw [small_ball_slit_eq C ε r hε hrε hSep c hc]
  exact oneSlitDisk_contractible c r hr

theorem strip_ball_nonempty (c : ℂ) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    (strip c ε ∩ Metric.ball c r).Nonempty := by
  refine ⟨c + ((r / 2 : ℝ) : ℂ), ?_, ?_⟩
  · simp only [strip, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero]
    constructor
    · linarith
    · constructor <;> linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith

theorem strip_ball_contractible (c : ℂ) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ContractibleSpace ↥(strip c ε ∩ Metric.ball c r) :=
  ((strip_convex c ε).inter (convex_ball c r)).contractibleSpace (strip_ball_nonempty c ε r hε hr)

theorem upperSide_ball_nonempty (c : ℂ) (ε r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    (upperSide c ε ∩ Metric.ball c r).Nonempty := by
  let s : ℝ := r / 4
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by dsimp [s]; linarith
  refine ⟨c + (s : ℂ) + (s : ℂ) * Complex.I, ?_, ?_⟩
  · simp only [upperSide, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_add]
    constructor
    · linarith
    · constructor <;> linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have he : c + (s : ℂ) + (s : ℂ) * Complex.I - c = (s : ℂ) + (s : ℂ) * Complex.I := by ring
    rw [he]
    have hNorm : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc
      ‖(s : ℂ) + (s : ℂ) * Complex.I‖ ≤ ‖(s : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = s + s := by rw [norm_mul, Complex.norm_I, mul_one, hNorm]
      _ < r := by dsimp [s]; linarith

theorem lowerSide_ball_nonempty (c : ℂ) (ε r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    (lowerSide c ε ∩ Metric.ball c r).Nonempty := by
  let s : ℝ := r / 4
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by dsimp [s]; linarith
  refine ⟨c + (s : ℂ) - (s : ℂ) * Complex.I, ?_, ?_⟩
  · simp only [lowerSide, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
    constructor
    · linarith
    · constructor <;> linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have he : c + (s : ℂ) - (s : ℂ) * Complex.I - c = (s : ℂ) - (s : ℂ) * Complex.I := by ring
    rw [he]
    have hNorm : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc
      ‖(s : ℂ) - (s : ℂ) * Complex.I‖ ≤ ‖(s : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = s + s := by rw [norm_mul, Complex.norm_I, mul_one, hNorm]
      _ < r := by dsimp [s]; linarith

theorem upperSide_ball_contractible (c : ℂ) (ε r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    ContractibleSpace ↥(upperSide c ε ∩ Metric.ball c r) :=
  ((upperSide_convex c ε).inter (convex_ball c r)).contractibleSpace
    (upperSide_ball_nonempty c ε r hr hrε)

theorem lowerSide_ball_contractible (c : ℂ) (ε r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    ContractibleSpace ↥(lowerSide c ε ∩ Metric.ball c r) :=
  ((lowerSide_convex c ε).inter (convex_ball c r)).contractibleSpace
    (lowerSide_ball_nonempty c ε r hr hrε)

end NLALocalSlitDisk

end

/-! Actual covering chart labels, overlap transition equivalences and connected-overlap constancy. -/

noncomputable section

namespace NLACoverTransition

open Set Function Topology
open NLASlitCoverTrivialisation

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

structure CoverChart (f : E → X) (U : Set X) (I : Type*) [TopologicalSpace I] where
  homeomorph : (I × U) ≃ₜ (f ⁻¹' U)
  projects : ∀ z, f (homeomorph z).val = z.2.val

namespace CoverChart

variable {f : E → X} {U V : Set X} {I J : Type*} [TopologicalSpace I] [TopologicalSpace J]
variable (χ : CoverChart f U I)

def point (i : I) (x : U) : E := (χ.homeomorph (i, x)).val

theorem point_projects (i : I) (x : U) : f (χ.point i x) = x.val := χ.projects (i, x)

theorem point_continuous (i : I) : Continuous (χ.point i) :=
  continuous_subtype_val.comp (χ.homeomorph.continuous.comp (continuous_const.prodMk continuous_id))

def label (z : f ⁻¹' U) : I := (χ.homeomorph.symm z).1

theorem label_continuous : Continuous χ.label := continuous_fst.comp χ.homeomorph.symm.continuous

theorem inverse_base (z : f ⁻¹' U) :
    (χ.homeomorph.symm z).2 = (⟨f z.val, z.property⟩ : U) := by
  apply Subtype.ext
  have h := χ.projects (χ.homeomorph.symm z)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

theorem point_label (z : f ⁻¹' U) :
    χ.point (χ.label z) ⟨f z.val, z.property⟩ = z.val := by
  have hp : (χ.label z, (⟨f z.val, z.property⟩ : U)) = χ.homeomorph.symm z :=
    Prod.ext rfl (χ.inverse_base z).symm
  change (χ.homeomorph (χ.label z, ⟨f z.val, z.property⟩)).val = z.val
  rw [hp, Homeomorph.apply_symm_apply]

theorem label_eq_of_point_eq (i : I) (x : U) {z : f ⁻¹' U}
    (h : z.val = χ.point i x) : χ.label z = i := by
  have hz : z = χ.homeomorph (i, x) := Subtype.ext h
  rw [label, hz, Homeomorph.symm_apply_apply]

variable (ψ : CoverChart f V J)

def transitionLabel (x : (U ∩ V : Set X)) (i : I) : J :=
  ψ.label ⟨χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩, by
    change f (χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩) ∈ V
    rw [χ.point_projects]
    exact ((mem_inter_iff x.val U V).mp x.property).2⟩

theorem transition_point (x : (U ∩ V : Set X)) (i : I) :
    ψ.point (χ.transitionLabel ψ x i) ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).2⟩ =
      χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩ := by
  have h := ψ.point_label ⟨χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩, by
    change f (χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩) ∈ V
    rw [χ.point_projects]
    exact ((mem_inter_iff x.val U V).mp x.property).2⟩
  simpa only [transitionLabel, χ.point_projects] using h

def overlapSwap (x : (U ∩ V : Set X)) : (V ∩ U : Set X) := ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).2, ((mem_inter_iff x.val U V).mp x.property).1⟩

def transitionEquiv (x : (U ∩ V : Set X)) : I ≃ J where
  toFun := χ.transitionLabel ψ x
  invFun := ψ.transitionLabel χ (overlapSwap x)
  left_inv i := by
    apply χ.label_eq_of_point_eq i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩
    exact χ.transition_point ψ x i
  right_inv j := by
    apply ψ.label_eq_of_point_eq j ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).2⟩
    exact ψ.transition_point χ (overlapSwap x) j

theorem transitionEquiv_apply (x : (U ∩ V : Set X)) (i : I) :
    χ.transitionEquiv ψ x i = χ.transitionLabel ψ x i := rfl

theorem transitionLabel_continuous (i : I) : Continuous (fun x : (U ∩ V : Set X) => χ.transitionLabel ψ x i) := by
  have hu : Continuous (fun x : (U ∩ V : Set X) => (⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩ : U)) :=
    continuous_subtype_val.subtype_mk _
  change Continuous (fun x : (U ∩ V : Set X) =>
    (ψ.homeomorph.symm ⟨χ.point i ⟨x.val, ((mem_inter_iff x.val U V).mp x.property).1⟩, _⟩).1)
  apply continuous_fst.comp
  apply ψ.homeomorph.symm.continuous.comp
  exact ((χ.point_continuous i).comp hu).subtype_mk _

theorem transitionLabel_constant [DiscreteTopology J] (D : Set ((U ∩ V : Set X))) (hD : IsPreconnected D)
    (x : (U ∩ V : Set X)) (hx : x ∈ D) (y : (U ∩ V : Set X)) (hy : y ∈ D) (i : I) :
    χ.transitionLabel ψ x i = χ.transitionLabel ψ y i :=
  hD.constant ((χ.transitionLabel_continuous ψ i).continuousOn) hx hy

theorem transitionEquiv_constant [DiscreteTopology J] (D : Set ((U ∩ V : Set X))) (hD : IsPreconnected D)
    (x : (U ∩ V : Set X)) (hx : x ∈ D) (y : (U ∩ V : Set X)) (hy : y ∈ D) :
    χ.transitionEquiv ψ x = χ.transitionEquiv ψ y := by
  ext i
  exact χ.transitionLabel_constant ψ D hD x hx y hy i

def transitionRatio (x y : (U ∩ V : Set X)) : Equiv.Perm I :=
  (χ.transitionEquiv ψ x).trans (χ.transitionEquiv ψ y).symm

end CoverChart

def chartOfSimplyConnected {f : E → X} (U : Set X)
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hf : IsCoveringMap (U.restrictPreimage f)) (x₀ : U) :
    CoverChart f U ((U.restrictPreimage f) ⁻¹' {x₀}) where
  homeomorph := coveringProductHomeomorph hf x₀
  projects z := congrArg Subtype.val (coveringProductHomeomorph_projects hf x₀ z)

end NLACoverTransition

end

/-! Compatible locally clopen sheet selections derive transition-group transitivity. -/

noncomputable section

namespace NLAClopenOrbitGluing

open Set

variable {E A ι : Type*} [TopologicalSpace E]

def gluedSelection (selected : ι → Set E) : Set E := ⋃ i, selected i

theorem gluedSelection_mem_iff (patch selected : ι → Set E)
    (hSub : ∀ i, selected i ⊆ patch i)
    (hAgree : ∀ i j x, x ∈ patch i → x ∈ patch j → (x ∈ selected i ↔ x ∈ selected j))
    (i : ι) (x : E) (hx : x ∈ patch i) :
    x ∈ gluedSelection selected ↔ x ∈ selected i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact (hAgree i j x hx (hSub j hj)).mpr hj
  · intro h
    exact mem_iUnion.mpr ⟨i, h⟩

theorem gluedSelection_compl (patch selected : ι → Set E)
    (hCover : ∀ x, ∃ i, x ∈ patch i)
    (hSub : ∀ i, selected i ⊆ patch i)
    (hAgree : ∀ i j x, x ∈ patch i → x ∈ patch j → (x ∈ selected i ↔ x ∈ selected j)) :
    (gluedSelection selected)ᶜ = ⋃ i, patch i \ selected i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := hCover x
    exact mem_iUnion.mpr ⟨i, hi, fun hs => hx (mem_iUnion.mpr ⟨i, hs⟩)⟩
  · intro hx hs
    obtain ⟨i, hi, hni⟩ := mem_iUnion.mp hx
    exact hni ((gluedSelection_mem_iff patch selected hSub hAgree i x hi).mp hs)

theorem gluedSelection_isClopen (patch selected : ι → Set E)
    (hCover : ∀ x, ∃ i, x ∈ patch i)
    (hSub : ∀ i, selected i ⊆ patch i)
    (hOpen : ∀ i, IsOpen (selected i))
    (hRelativeComplement : ∀ i, IsOpen (patch i \ selected i))
    (hAgree : ∀ i j x, x ∈ patch i → x ∈ patch j → (x ∈ selected i ↔ x ∈ selected j)) :
    IsClopen (gluedSelection selected) := by
  have hO : IsOpen (gluedSelection selected) := isOpen_iUnion hOpen
  have hC : IsOpen (gluedSelection selected)ᶜ := by
    rw [gluedSelection_compl patch selected hCover hSub hAgree]
    exact isOpen_iUnion hRelativeComplement
  exact ⟨by simpa only [compl_compl] using hC.isClosed_compl, hO⟩

theorem gluedSelection_empty_or_univ [PreconnectedSpace E]
    (patch selected : ι → Set E) (hCover : ∀ x, ∃ i, x ∈ patch i)
    (hSub : ∀ i, selected i ⊆ patch i)
    (hOpen : ∀ i, IsOpen (selected i))
    (hRelativeComplement : ∀ i, IsOpen (patch i \ selected i))
    (hAgree : ∀ i j x, x ∈ patch i → x ∈ patch j → (x ∈ selected i ↔ x ∈ selected j)) :
    gluedSelection selected = ∅ ∨ gluedSelection selected = univ :=
  isClopen_iff.mp (gluedSelection_isClopen patch selected hCover hSub hOpen hRelativeComplement hAgree)

def labelSelection (patch : Set E) (label : E → A) (O : Set A) : Set E :=
  patch ∩ label ⁻¹' O

theorem labelSelection_open [TopologicalSpace A] [DiscreteTopology A]
    (patch : Set E) (label : E → A) (O : Set A)
    (hPatch : IsOpen patch) (hLabel : ContinuousOn label patch) :
    IsOpen (labelSelection patch label O) ∧ IsOpen (patch \ labelSelection patch label O) := by
  have hComp : patch \ labelSelection patch label O = patch ∩ label ⁻¹' Oᶜ := by
    ext x
    simp [labelSelection]
  exact ⟨hLabel.isOpen_inter_preimage hPatch (isOpen_discrete O),
    hComp ▸ hLabel.isOpen_inter_preimage hPatch (isOpen_discrete Oᶜ)⟩

def bridgePatch (U : Set E) (V : ι → Set E) : Option ι → Set E
  | none => U
  | some i => V i

def bridgeLabel (base : E → A) (side : ι → E → A) : Option ι → E → A
  | none => base
  | some i => side i

/-- The local overlap relation is either the lower identity or the upper
transition g_i. Disjoint side patches eliminate all other overlaps. -/
theorem bridge_label_compatibility (U : Set E) (V : ι → Set E)
    (base : E → A) (side : ι → E → A) (g : ι → Equiv.Perm A) (O : Set A)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i → side i x = base x ∨ side i x = g i (base x))
    (hInvariant : ∀ i a, g i a ∈ O ↔ a ∈ O) :
    ∀ p q x, x ∈ bridgePatch U V p → x ∈ bridgePatch U V q →
      (x ∈ labelSelection (bridgePatch U V p) (bridgeLabel base side p) O ↔
        x ∈ labelSelection (bridgePatch U V q) (bridgeLabel base side q) O) := by
  have hCompatible : ∀ i x, x ∈ U → x ∈ V i → (base x ∈ O ↔ side i x ∈ O) := by
    intro i x hxU hxV
    rcases hTransition i x hxU hxV with he | he
    · rw [he]
    · rw [he]
      exact (hInvariant i (base x)).symm
  intro p q x hp hq
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some j =>
      exact ⟨fun h => ⟨hq, (hCompatible j x hp hq).mp h.2⟩,
        fun h => ⟨hp, (hCompatible j x hp hq).mpr h.2⟩⟩
  | some i =>
    cases q with
    | none =>
      exact ⟨fun h => ⟨hq, (hCompatible i x hq hp).mpr h.2⟩,
        fun h => ⟨hp, (hCompatible i x hq hp).mp h.2⟩⟩
    | some j =>
      by_cases hij : i = j
      · subst j
        rfl
      · exact False.elim ((Set.disjoint_left.mp (hDisjoint i j hij)) hp hq)

/-- Actual connected-total-space criterion for invariant sheet selections.
Labels of every sheet are realized in U; no transitivity is assumed. -/
theorem bridge_invariant_set_empty_or_univ [PreconnectedSpace E]
    [TopologicalSpace A] [DiscreteTopology A]
    (U : Set E) (V : ι → Set E) (base : E → A) (side : ι → E → A)
    (g : ι → Equiv.Perm A)
    (hCover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hBase : ContinuousOn base U) (hSide : ∀ i, ContinuousOn (side i) (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i → side i x = base x ∨ side i x = g i (base x))
    (hRealized : ∀ a, ∃ x, x ∈ U ∧ base x = a)
    (O : Set A) (hInvariant : ∀ i a, g i a ∈ O ↔ a ∈ O) : O = ∅ ∨ O = univ := by
  let P := bridgePatch U V
  let S := fun p => labelSelection (P p) (bridgeLabel base side p) O
  have hCoverP : ∀ x, ∃ p, x ∈ P p := by
    intro x
    rcases hCover x with hx | ⟨i, hi⟩
    · exact ⟨none, hx⟩
    · exact ⟨some i, hi⟩
  have hSub : ∀ p, S p ⊆ P p := fun _ _ hx => hx.1
  have hOpen : ∀ p, IsOpen (S p) ∧ IsOpen (P p \ S p) := by
    intro p
    cases p with
    | none => exact labelSelection_open U base O hU hBase
    | some i => exact labelSelection_open (V i) (side i) O (hV i) (hSide i)
  have hAgree := bridge_label_compatibility U V base side g O hDisjoint hTransition hInvariant
  rcases gluedSelection_empty_or_univ P S hCoverP hSub (fun p => (hOpen p).1)
      (fun p => (hOpen p).2) hAgree with hEmpty | hUniv
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨x, hxU, hxa⟩ := hRealized a
    have hxS : x ∈ S none := by
      refine ⟨hxU, ?_⟩
      change base x ∈ O
      rw [hxa]
      exact ha
    have : x ∈ gluedSelection S := mem_iUnion.mpr ⟨none, hxS⟩
    simpa only [hEmpty, mem_empty_iff_false] using this
  · right
    apply Set.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨x, hxU, hxa⟩ := hRealized a
    have hx : x ∈ gluedSelection S := by rw [hUniv]; trivial
    have hxS := (gluedSelection_mem_iff P S hSub hAgree none x hxU).mp hx
    exact hxa ▸ hxS.2

def transitionGroup (g : ι → Equiv.Perm A) : Subgroup (Equiv.Perm A) :=
  Subgroup.closure (Set.range g)

theorem transitionGroup_generator_mem (g : ι → Equiv.Perm A) (i : ι) :
    g i ∈ transitionGroup g := Subgroup.subset_closure ⟨i, rfl⟩

theorem transitionGroup_orbit_invariant (g : ι → Equiv.Perm A) (a b : A) (i : ι) :
    g i b ∈ MulAction.orbit (transitionGroup g) a ↔ b ∈ MulAction.orbit (transitionGroup g) a := by
  let h : transitionGroup g := ⟨g i, transitionGroup_generator_mem g i⟩
  constructor
  · intro hb
    change h • b ∈ MulAction.orbit (transitionGroup g) a at hb
    have := MulAction.mem_orbit_of_mem_orbit h⁻¹ hb
    simpa using this
  · intro hb
    change h • b ∈ MulAction.orbit (transitionGroup g) a
    exact MulAction.mem_orbit_of_mem_orbit h hb

theorem transitionGroup_isPretransitive_of_invariant_sets (g : ι → Equiv.Perm A)
    (hTrivial : ∀ O : Set A, (∀ i a, g i a ∈ O ↔ a ∈ O) → O = ∅ ∨ O = univ) :
    MulAction.IsPretransitive (transitionGroup g) A := by
  apply MulAction.IsPretransitive.mk
  intro a b
  have hOrbit : MulAction.orbit (transitionGroup g) a = univ := by
    rcases hTrivial _ (fun i x => transitionGroup_orbit_invariant g a x i) with hEmpty | hUniv
    · have := MulAction.mem_orbit_self (M := transitionGroup g) a
      simpa only [hEmpty, mem_empty_iff_false] using this
    · exact hUniv
  exact MulAction.mem_orbit_iff.mp (by rw [hOrbit]; trivial)

/-- The actual upper/lower transition permutations generate a transitive
subgroup, proved by topological gluing rather than supplied as a group premise. -/
theorem bridge_transitionGroup_isPretransitive [PreconnectedSpace E]
    [TopologicalSpace A] [DiscreteTopology A]
    (U : Set E) (V : ι → Set E) (base : E → A) (side : ι → E → A)
    (g : ι → Equiv.Perm A)
    (hCover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hBase : ContinuousOn base U) (hSide : ∀ i, ContinuousOn (side i) (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i → side i x = base x ∨ side i x = g i (base x))
    (hRealized : ∀ a, ∃ x, x ∈ U ∧ base x = a) :
    MulAction.IsPretransitive (transitionGroup g) A :=
  transitionGroup_isPretransitive_of_invariant_sets g
    (bridge_invariant_set_empty_or_univ U V base side g hCover hU hV hBase hSide
      hDisjoint hTransition hRealized)

/-- Converting two actual transition bijections to the common-label upper
transition used by the gluing criterion. -/
def bridgePermutation {B : Type*} (lower upper : A ≃ B) : Equiv.Perm A :=
  upper.trans lower.symm

theorem bridgePermutation_apply {B : Type*} (lower upper : A ≃ B) (a : A) :
    bridgePermutation lower upper a = lower.symm (upper a) := rfl

/-- Invariance under lower^{-1} upper makes the two transported selections
identical, which is precisely the compatibility needed on the two overlap sides. -/
theorem bridgePermutation_image_eq_of_invariant {B : Type*} (lower upper : A ≃ B)
    (O : Set A) (hInvariant : ∀ a, bridgePermutation lower upper a ∈ O ↔ a ∈ O) :
    upper '' O = lower '' O := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨lower.symm (upper a), (hInvariant a).mpr ha, lower.apply_symm_apply _⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨upper.symm (lower a), (hInvariant _).mp ?_, upper.apply_symm_apply _⟩
    simpa [bridgePermutation] using ha

/-- Direct interface for actual lower/upper transition bijections between the
U-labelled and V_i-labelled fibres. Only continuity of the actual local labels,
the proved overlap equations, and connectedness are premises. -/
theorem two_chart_transitionGroup_isPretransitive [PreconnectedSpace E]
    [TopologicalSpace A] [DiscreteTopology A] {B : ι → Type*}
    [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    (U : Set E) (V : ι → Set E) (base : E → A) (side : ∀ i, E → B i)
    (lower upper : ∀ i, A ≃ B i)
    (hCover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hBase : ContinuousOn base U) (hSide : ∀ i, ContinuousOn (side i) (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i →
      side i x = lower i (base x) ∨ side i x = upper i (base x))
    (hRealized : ∀ a, ∃ x, x ∈ U ∧ base x = a) :
    MulAction.IsPretransitive (transitionGroup (fun i => bridgePermutation (lower i) (upper i))) A := by
  apply bridge_transitionGroup_isPretransitive U V base (fun i x => (lower i).symm (side i x))
    (fun i => bridgePermutation (lower i) (upper i)) hCover hU hV hBase
  · intro i
    exact (continuous_of_discreteTopology (f := (lower i).symm)).comp_continuousOn (hSide i)
  · exact hDisjoint
  · intro i x hxU hxV
    rcases hTransition i x hxU hxV with hLower | hUpper
    · left
      rw [hLower, Equiv.symm_apply_apply]
    · right
      rw [hUpper]
      rfl
  · exact hRealized

end NLAClopenOrbitGluing

end

/-! Actual cover chart labels and local transitions feed the clopen orbit criterion. -/

noncomputable section

namespace NLACoverChartGluing

open Set NLACoverTransition NLAClopenOrbitGluing

variable {E X I J : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace I] [TopologicalSpace J]
variable {f : E → X} {U V : Set X}

def extendedLabel (χ : CoverChart f U I) (default : I) (z : E) : I := by
  classical
  exact if h : f z ∈ U then χ.label ⟨z, h⟩ else default

theorem extendedLabel_eq (χ : CoverChart f U I) (default : I) (z : E) (hz : f z ∈ U) :
    extendedLabel χ default z = χ.label ⟨z, hz⟩ := by
  simp [extendedLabel, hz]

theorem extendedLabel_continuousOn (χ : CoverChart f U I) (default : I) :
    ContinuousOn (extendedLabel χ default) (f ⁻¹' U) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert χ.label_continuous using 1
  funext z
  exact extendedLabel_eq χ default z.val z.property

theorem extendedLabel_point (χ : CoverChart f U I) (default i : I) (x : U) :
    extendedLabel χ default (χ.point i x) = i := by
  have hMem : f (χ.point i x) ∈ U := by
    rw [χ.point_projects]
    exact x.property
  rw [extendedLabel_eq χ default _ hMem]
  exact χ.label_eq_of_point_eq i x rfl

theorem extendedLabel_realized (χ : CoverChart f U I) (default : I) (x : U) :
    ∀ i, ∃ z, z ∈ f ⁻¹' U ∧ extendedLabel χ default z = i := by
  intro i
  refine ⟨χ.point i x, ?_, extendedLabel_point χ default i x⟩
  change f (χ.point i x) ∈ U
  rw [χ.point_projects]
  exact x.property

/-- This is the equation of the actual chart labels of the actual same total
space point; the transition on the right is the chart-induced equivalence. -/
theorem extendedLabel_transition (χ : CoverChart f U I) (ψ : CoverChart f V J)
    (defaultI : I) (defaultJ : J) (z : E) (hzU : f z ∈ U) (hzV : f z ∈ V) :
    extendedLabel ψ defaultJ z =
      χ.transitionEquiv ψ ⟨f z, hzU, hzV⟩ (extendedLabel χ defaultI z) := by
  rw [extendedLabel_eq ψ defaultJ z hzV, extendedLabel_eq χ defaultI z hzU]
  change ψ.label ⟨z, hzV⟩ =
    ψ.label ⟨χ.point (χ.label ⟨z, hzU⟩) ⟨f z, hzU⟩, by
      change f (χ.point (χ.label ⟨z, hzU⟩) ⟨f z, hzU⟩) ∈ V
      rw [χ.point_projects]
      exact hzV⟩
  exact congrArg ψ.label (Subtype.ext (χ.point_label ⟨z, hzU⟩).symm)

/-- Actual covering-chart assembly. The only transition equations supplied are
the already established local lower/upper chart equations; transitivity is
concluded from the connected actual total space and the open cover. -/
theorem actual_chart_transitionGroup_isPretransitive
    [PreconnectedSpace E] {A ι : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    (f : E → X) (hf : Continuous f) (U : Set X) (V : ι → Set X)
    (χ : CoverChart f U A) (ψ : ∀ i, CoverChart f (V i) (B i))
    (lower upper : ∀ i, A ≃ B i) (default : A) (x₀ : U)
    (hCover : ∀ z : E, f z ∈ U ∨ ∃ i, f z ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i (x : (U ∩ V i : Set X)),
      χ.transitionEquiv (ψ i) x = lower i ∨ χ.transitionEquiv (ψ i) x = upper i) :
    MulAction.IsPretransitive (transitionGroup (fun i => bridgePermutation (lower i) (upper i))) A := by
  apply two_chart_transitionGroup_isPretransitive (f ⁻¹' U) (fun i => f ⁻¹' V i)
    (extendedLabel χ default) (fun i => extendedLabel (ψ i) (lower i default))
    lower upper hCover (hU.preimage hf) (fun i => (hV i).preimage hf)
    (extendedLabel_continuousOn χ default) (fun i => extendedLabel_continuousOn (ψ i) (lower i default))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact (Set.disjoint_left.mp (hDisjoint i j hij)) hzi hzj
  · intro i z hzU hzV
    have hLabels := extendedLabel_transition χ (ψ i) default (lower i default) z hzU hzV
    rcases hTransition i ⟨f z, hzU, hzV⟩ with hLower | hUpper
    · left
      rw [hLabels, hLower]
    · right
      rw [hLabels, hUpper]
  · exact extendedLabel_realized χ default x₀

end NLACoverChartGluing

end

/-! Pointwise orbit gluing for local blocks without all ambient labels realized. -/

noncomputable section

namespace NLAClopenOrbitGluing

open Set

/-- A local connected total space need only realize the labels at the two
points being compared. It need not realize every label of the ambient fibre. -/
theorem bridge_baseLabels_same_orbit {E A ι : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] [TopologicalSpace A] [DiscreteTopology A]
    (U : Set E) (V : ι → Set E) (base : E → A) (side : ι → E → A)
    (g : ι → Equiv.Perm A)
    (hCover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hBase : ContinuousOn base U) (hSide : ∀ i, ContinuousOn (side i) (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i → side i x = base x ∨ side i x = g i (base x))
    (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ h : transitionGroup g, h • base x = base y := by
  let O := MulAction.orbit (transitionGroup g) (base x)
  let P := bridgePatch U V
  let S := fun p => labelSelection (P p) (bridgeLabel base side p) O
  have hCoverP : ∀ z, ∃ p, z ∈ P p := by
    intro z
    rcases hCover z with hz | ⟨i, hi⟩
    · exact ⟨none, hz⟩
    · exact ⟨some i, hi⟩
  have hSub : ∀ p, S p ⊆ P p := fun _ _ hz => hz.1
  have hOpen : ∀ p, IsOpen (S p) ∧ IsOpen (P p \ S p) := by
    intro p
    cases p with
    | none => exact labelSelection_open U base O hU hBase
    | some i => exact labelSelection_open (V i) (side i) O (hV i) (hSide i)
  have hInvariant : ∀ i a, g i a ∈ O ↔ a ∈ O :=
    fun i a => transitionGroup_orbit_invariant g (base x) a i
  have hAgree := bridge_label_compatibility U V base side g O hDisjoint hTransition hInvariant
  have hxS : x ∈ S none := ⟨hx, MulAction.mem_orbit_self (M := transitionGroup g) (base x)⟩
  have hxUnion : x ∈ gluedSelection S := mem_iUnion.mpr ⟨none, hxS⟩
  rcases gluedSelection_empty_or_univ P S hCoverP hSub (fun p => (hOpen p).1)
      (fun p => (hOpen p).2) hAgree with hEmpty | hUniv
  · have : x ∈ (∅ : Set E) := by rw [← hEmpty]; exact hxUnion
    exact False.elim this
  · have hyUnion : y ∈ gluedSelection S := by rw [hUniv]; trivial
    have hyS := (gluedSelection_mem_iff P S hSub hAgree none y hy).mp hyUnion
    exact MulAction.mem_orbit_iff.mp hyS.2

/-- Actual lower/upper transition version of the pointwise orbit conclusion.
This permits a local block carrying only a subset of the ambient A-labels. -/
theorem two_chart_baseLabels_same_orbit {E A ι : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] [TopologicalSpace A] [DiscreteTopology A]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, DiscreteTopology (B i)]
    (U : Set E) (V : ι → Set E) (base : E → A) (side : ∀ i, E → B i)
    (lower upper : ∀ i, A ≃ B i)
    (hCover : ∀ x, x ∈ U ∨ ∃ i, x ∈ V i)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hBase : ContinuousOn base U) (hSide : ∀ i, ContinuousOn (side i) (V i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hTransition : ∀ i x, x ∈ U → x ∈ V i →
      side i x = lower i (base x) ∨ side i x = upper i (base x))
    (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ h : transitionGroup (fun i => bridgePermutation (lower i) (upper i)), h • base x = base y := by
  apply bridge_baseLabels_same_orbit U V base (fun i z => (lower i).symm (side i z))
    (fun i => bridgePermutation (lower i) (upper i)) hCover hU hV hBase
  · intro i
    exact (continuous_of_discreteTopology (f := (lower i).symm)).comp_continuousOn (hSide i)
  · exact hDisjoint
  · intro i z hzU hzV
    rcases hTransition i z hzU hzV with hLower | hUpper
    · left
      rw [hLower, Equiv.symm_apply_apply]
    · right
      rw [hUpper]
      rfl
  · exact hx
  · exact hy

end NLAClopenOrbitGluing

end

/-! Actual monodromy naturality from continuous covering semiconjugacy and unique lifts. -/

noncomputable section

namespace NLACoveringNaturality

open Set Function unitInterval

variable {E E' X X' : Type*} [TopologicalSpace E] [TopologicalSpace E']
variable [TopologicalSpace X] [TopologicalSpace X']
variable {f : E → X} {g : E' → X'}

def fiberMap (A : E → E') (B : X → X') (hcomm : ∀ e, g (A e) = B (f e))
    (x : X) (e : f ⁻¹' {x}) : g ⁻¹' {B x} :=
  ⟨A e.val, (hcomm e.val).trans (congrArg B e.property)⟩

theorem fiberMap_injective (A : E → E') (B : X → X') (hcomm : ∀ e, g (A e) = B (f e))
    (hA : Injective A) (x : X) : Injective (fiberMap A B hcomm x) := by
  intro a b h
  apply Subtype.ext
  exact hA (congrArg Subtype.val h)

theorem monodromy_natural (hf : IsCoveringMap f) (hg : IsCoveringMap g)
    (A : E → E') (B : X → X') (hA : Continuous A) (hB : Continuous B)
    (hcomm : ∀ e, g (A e) = B (f e)) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : f ⁻¹' {x}) :
    fiberMap A B hcomm y (hf.monodromy γ e) =
      hg.monodromy (γ.map ⟨B, hB⟩) (fiberMap A B hcomm x e) := by
  obtain ⟨γ⟩ := γ
  let Γ : C(I, E') := (⟨A, hA⟩ : C(E, E')).comp (hf.liftPath γ e (γ.source.trans e.property.symm))
  have hlifts : g ∘ Γ = γ.map hB := by
    ext t
    exact (hcomm _).trans (congrArg B (congrFun (hf.liftPath_lifts γ e (γ.source.trans e.property.symm)) t))
  have hstart : Γ 0 = (fiberMap A B hcomm x e : E') := by
    change A (hf.liftPath γ e (γ.source.trans e.property.symm) 0) = A e.val
    rw [hf.liftPath_zero]
  have h := hg.monodromy_eq_apply_one hlifts hstart
  apply Subtype.ext
  change A (hf.liftPath γ e (γ.source.trans e.property.symm) 1) =
    (hg.monodromy (.mk (γ.map hB)) (fiberMap A B hcomm x e) : E')
  exact h.symm

theorem monodromyPerm_natural (hf : IsCoveringMap f) (hg : IsCoveringMap g)
    (A : E → E') (B : X → X') (hA : Continuous A) (hB : Continuous B)
    (hcomm : ∀ e, g (A e) = B (f e)) (x : X)
    (γ : FundamentalGroup X x) (e : f ⁻¹' {x}) :
    fiberMap A B hcomm x (hf.monodromyPerm x γ e) =
      hg.monodromyPerm (B x) (FundamentalGroup.map ⟨B, hB⟩ x γ) (fiberMap A B hcomm x e) := by
  exact monodromy_natural hf hg A B hA hB hcomm γ.asHom e

end NLACoveringNaturality

end

/-! Actual two-chart based-loop monodromy is the upper-lower transition ratio. -/

noncomputable section

namespace NLAChartLoopMonodromy

open Set Function unitInterval
open NLACoverTransition NLACoverTransition.CoverChart

variable {E X ι J : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable [TopologicalSpace ι] [TopologicalSpace J]
variable {f : E → X} {U V : Set X}

def chartFiberEquiv (χ : CoverChart f U ι) (x : U) : ι ≃ (f ⁻¹' {x.val}) where
  toFun i := ⟨χ.point i x, χ.point_projects i x⟩
  invFun e := χ.label ⟨e.val, by change f e.val ∈ U; rw [show f e.val = x.val from e.property]; exact x.property⟩
  left_inv i := χ.label_eq_of_point_eq i x rfl
  right_inv e := by
    apply Subtype.ext
    simpa only [show f e.val = x.val from e.property] using
      χ.point_label ⟨e.val, by change f e.val ∈ U; rw [show f e.val = x.val from e.property]; exact x.property⟩

theorem chart_path_monodromy (hf : IsCoveringMap f) (χ : CoverChart f U ι)
    {x y : U} (γ : Path x y) (i : ι) :
    hf.monodromy (.mk (γ.map continuous_subtype_val)) (chartFiberEquiv χ x i) =
      chartFiberEquiv χ y i := by
  let Γ : C(I, E) := ⟨fun t => χ.point i (γ t), (χ.point_continuous i).comp γ.continuous⟩
  have hlifts : f ∘ Γ = γ.map continuous_subtype_val := by
    ext t
    exact χ.point_projects i (γ t)
  have hstart : Γ 0 = (chartFiberEquiv χ x i : E) := congrArg (χ.point i) γ.source
  apply Subtype.ext
  exact (hf.monodromy_eq_apply_one hlifts hstart).trans (congrArg (χ.point i) γ.target)

theorem chartFiberEquiv_transition (χ : CoverChart f U ι) (ψ : CoverChart f V J)
    (x : (U ∩ V : Set X)) (i : ι) :
    chartFiberEquiv χ ⟨x.val, (mem_inter_iff x.val U V).mp x.property |>.1⟩ i =
      chartFiberEquiv ψ ⟨x.val, (mem_inter_iff x.val U V).mp x.property |>.2⟩ (χ.transitionEquiv ψ x i) := by
  apply Subtype.ext
  exact (χ.transition_point ψ x i).symm

def twoChartLoop (a b : (U ∩ V : Set X))
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩) : Path a.val a.val :=
  (γ.map continuous_subtype_val).trans (δ.map continuous_subtype_val)

theorem twoChartLoop_monodromy (hf : IsCoveringMap f)
    (χ : CoverChart f U ι) (ψ : CoverChart f V J) (a b : (U ∩ V : Set X))
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩) (i : ι) :
    hf.monodromy (.mk (twoChartLoop a b γ δ))
      (chartFiberEquiv χ ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ i) =
      chartFiberEquiv χ ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩
        (χ.transitionRatio ψ b a i) := by
  rw [twoChartLoop, Path.Homotopic.Quotient.mk_trans, hf.monodromy_trans_apply,
    chart_path_monodromy hf χ γ i, chartFiberEquiv_transition χ ψ b i,
    chart_path_monodromy hf ψ δ (χ.transitionEquiv ψ b i)]
  have h := chartFiberEquiv_transition χ ψ a
    ((χ.transitionEquiv ψ a).symm (χ.transitionEquiv ψ b i))
  simpa only [Equiv.apply_symm_apply, transitionRatio, Equiv.trans_apply] using h.symm

def basedTwoChartLoop (x₀ : U) (a b : (U ∩ V : Set X))
    (α : Path x₀ ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩)
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩) : Path x₀.val x₀.val :=
  (α.map continuous_subtype_val).trans
    ((twoChartLoop a b γ δ).trans (α.symm.map continuous_subtype_val))

theorem basedTwoChartLoop_monodromy (hf : IsCoveringMap f)
    (χ : CoverChart f U ι) (ψ : CoverChart f V J) (x₀ : U) (a b : (U ∩ V : Set X))
    (α : Path x₀ ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩)
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩) (i : ι) :
    hf.monodromy (.mk (basedTwoChartLoop x₀ a b α γ δ)) (chartFiberEquiv χ x₀ i) =
      chartFiberEquiv χ x₀ (χ.transitionRatio ψ b a i) := by
  simp only [basedTwoChartLoop, Path.Homotopic.Quotient.mk_trans, hf.monodromy_trans_apply]
  rw [chart_path_monodromy hf χ α i, twoChartLoop_monodromy hf χ ψ a b γ δ i,
    chart_path_monodromy hf χ α.symm (χ.transitionRatio ψ b a i)]

theorem basedTwoChartLoop_monodromyPerm (hf : IsCoveringMap f)
    (χ : CoverChart f U ι) (ψ : CoverChart f V J) (x₀ : U) (a b : (U ∩ V : Set X))
    (α : Path x₀ ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩)
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩) (i : ι) :
    hf.monodromyPerm x₀.val (FundamentalGroup.fromArrow (.mk (basedTwoChartLoop x₀ a b α γ δ)))
      (chartFiberEquiv χ x₀ i) = chartFiberEquiv χ x₀ (χ.transitionRatio ψ b a i) :=
  basedTwoChartLoop_monodromy hf χ ψ x₀ a b α γ δ i

end NLAChartLoopMonodromy

end

/-! Actual transitive monodromy and nonempty fiber imply total-space path connectedness. -/

noncomputable section

namespace NLACoverMonodromyConnected

open Set unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

theorem pathConnectedSpace_of_monodromy_transitive [PathConnectedSpace X]
    {f : E → X} (hf : IsCoveringMap f) (x₀ : X) (e₀ : f ⁻¹' {x₀})
    (htrans : ∀ a b : f ⁻¹' {x₀}, ∃ γ : FundamentalGroup X x₀,
      hf.monodromyPerm x₀ γ a = b) : PathConnectedSpace E := by
  refine { nonempty := ⟨e₀.val⟩, joined := ?_ }
  intro a b
  let α := PathConnectedSpace.somePath (f a) x₀
  let β := PathConnectedSpace.somePath (f b) x₀
  let A := hf.liftPath α a α.source
  let B := hf.liftPath β b β.source
  let a₀ : f ⁻¹' {x₀} :=
    ⟨A 1, (congrFun (hf.liftPath_lifts α a α.source) 1).trans α.target⟩
  let b₀ : f ⁻¹' {x₀} :=
    ⟨B 1, (congrFun (hf.liftPath_lifts β b β.source) 1).trans β.target⟩
  have ha : Joined a a₀.val := ⟨⟨A, hf.liftPath_zero α a α.source, rfl⟩⟩
  have hb : Joined b b₀.val := ⟨⟨B, hf.liftPath_zero β b β.source, rfl⟩⟩
  obtain ⟨γ, hγ⟩ := htrans a₀ b₀
  change hf.monodromy γ.asHom a₀ = b₀ at hγ
  let Γ : Path.Homotopic.Quotient a₀.val b₀.val :=
    (hf.liftPathQuotient γ.asHom a₀).cast rfl (congrArg Subtype.val hγ).symm
  have hab : Joined a₀.val b₀.val := ⟨Γ.out⟩
  exact ha.trans (hab.trans hb.symm)

theorem pathConnectedSpace_of_single_monodromy_orbit [PathConnectedSpace X]
    {f : E → X} (hf : IsCoveringMap f) (x₀ : X) (e₀ : f ⁻¹' {x₀})
    (γ : FundamentalGroup X x₀)
    (horbit : ∀ a b : f ⁻¹' {x₀}, ∃ k : ℕ, hf.monodromyPerm x₀ (γ ^ k) a = b) :
    PathConnectedSpace E := by
  apply pathConnectedSpace_of_monodromy_transitive hf x₀ e₀
  intro a b
  obtain ⟨k, hk⟩ := horbit a b
  exact ⟨γ ^ k, hk⟩

end NLACoverMonodromyConnected

end

/-! Explicit small power-chart lifts and actual embedded-lift monodromy endpoints. -/

noncomputable section

namespace NLALocalPowerChartLoops

open Set Filter Topology Metric
open scoped Topology

def turn (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * (t : ℂ)

def rootPhase (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

def rootCurve (n : ℕ) (a : ℂ) (t : unitInterval) : ℂ :=
  a * Complex.exp (turn t.val / (n : ℂ))

theorem rootCurve_continuous (n : ℕ) (a : ℂ) : Continuous (rootCurve n a) := by
  change Continuous (fun θ : unitInterval =>
    a * Complex.exp (2 * Real.pi * Complex.I * (θ.val : ℂ) / (n : ℂ)))
  fun_prop

theorem rootCurve_zero (n : ℕ) (a : ℂ) : rootCurve n a 0 = a := by
  simp [rootCurve, turn]

theorem rootCurve_one (n : ℕ) (a : ℂ) : rootCurve n a 1 = a * rootPhase n := by
  simp [rootCurve, turn, rootPhase]

theorem rootCurve_pow (n : ℕ) (hn : n ≠ 0) (a : ℂ) (ha : a ^ n = 1) (t : unitInterval) :
    rootCurve n a t ^ n = Complex.exp (turn t.val) := by
  rw [rootCurve, mul_pow, ha, one_mul, ← Complex.exp_nat_mul]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hn]

theorem rootCurve_norm (n : ℕ) (a : ℂ) (t : unitInterval) : ‖rootCurve n a t‖ = ‖a‖ := by
  simp [rootCurve, Complex.norm_exp, turn, Complex.div_re, Complex.mul_re, Complex.mul_im]

theorem rootCurve_norm_one (n : ℕ) (hn : n ≠ 0) (a : ℂ) (ha : a ^ n = 1)
    (t : unitInterval) : ‖rootCurve n a t‖ = 1 := by
  rw [rootCurve_norm]
  exact Complex.norm_eq_one_of_pow_eq_one ha hn

def smallCircleLoop (t : ℂ) (r : ℝ) (n : ℕ) : Path (t + (r : ℂ) ^ n) (t + (r : ℂ) ^ n) where
  toFun θ := t + (r : ℂ) ^ n * Complex.exp (turn θ.val)
  continuous_toFun := by dsimp [turn]; fun_prop
  source' := by simp [turn]
  target' := by simp [turn, Complex.exp_two_pi_mul_I]

theorem smallCircleLoop_norm (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (θ : unitInterval) :
    ‖smallCircleLoop t r n θ - t‖ = r ^ n := by
  simp [smallCircleLoop, Complex.norm_exp, turn, Complex.mul_re, Complex.mul_im,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem smallCircleLoop_ne_center (t : ℂ) (r : ℝ) (hr : 0 < r) (n : ℕ) (θ : unitInterval) :
    smallCircleLoop t r n θ ≠ t := by
  intro heq
  have h := smallCircleLoop_norm t r hr.le n θ
  rw [heq, sub_self, norm_zero] at h
  exact (pow_pos hr n).ne h

/-- The inverse of an actual local chart maps some whole target ball back
inside any prescribed open neighborhood of its source point. -/
theorem exists_chart_target_radius (χ : OpenPartialHomeomorph ℂ ℂ) (w : ℂ)
    (hwχ : w ∈ χ.source) (hχw : χ w = 0) (V : Set ℂ) (hV : IsOpen V) (hwV : w ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → z ∈ χ.target ∧ χ.symm z ∈ V := by
  have h0Target : (0 : ℂ) ∈ χ.target := hχw ▸ χ.map_source hwχ
  have hInv0 : χ.symm 0 = w := by rw [← hχw, χ.left_inv hwχ]
  have hVInv : ∀ᶠ z in 𝓝 (0 : ℂ), χ.symm z ∈ V :=
    (χ.continuousAt_symm h0Target).eventually (hV.mem_nhds (hInv0.symm ▸ hwV))
  have hAll : {z : ℂ | z ∈ χ.target ∧ χ.symm z ∈ V} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (χ.open_target.mem_nhds h0Target) hVInv
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨δ, hδ, fun z hz => hBall (by simpa only [Metric.mem_ball, dist_zero_right] using hz)⟩

/-- Every normalized root is lifted through the actual inverse chart. All
curves stay inside V and project to the same positively oriented small circle.
This is explicit lift data for a subsequent actual-monodromy calculation. -/
theorem exists_small_chart_root_lifts (F : ℂ → ℂ) (χ : OpenPartialHomeomorph ℂ ℂ)
    (w t : ℂ) (n : ℕ) (hn : n ≠ 0) (hwχ : w ∈ χ.source) (hχw : χ w = 0)
    (V : Set ℂ) (hV : IsOpen V) (hwV : w ∈ V)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ a : ℂ, a ^ n = 1 →
      ∃ Γ : C(unitInterval, ℂ),
        Γ 0 = χ.symm ((r : ℂ) * a) ∧
        Γ 1 = χ.symm ((r : ℂ) * a * rootPhase n) ∧
        (∀ θ, Γ θ ∈ V) ∧ ∀ θ, F (Γ θ) = smallCircleLoop t r n θ := by
  obtain ⟨δ, hδ, hTarget⟩ := exists_chart_target_radius χ w hwχ hχw V hV hwV
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ a ha
  let inner : C(unitInterval, ℂ) :=
    ⟨fun θ => (r : ℂ) * rootCurve n a θ, by exact continuous_const.mul (rootCurve_continuous n a)⟩
  have hNorm : ∀ θ, ‖inner θ‖ = r := by
    intro θ
    simp only [inner, ContinuousMap.coe_mk, norm_mul, rootCurve_norm_one n hn a ha,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hIn : ∀ θ, inner θ ∈ χ.target ∧ χ.symm (inner θ) ∈ V :=
    fun θ => hTarget _ (by rw [hNorm]; exact hrδ)
  have hCont : Continuous (fun θ => χ.symm (inner θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (χ.continuousAt_symm (hIn θ).1).comp inner.continuous.continuousAt
  let Γ : C(unitInterval, ℂ) := ⟨fun θ => χ.symm (inner θ), hCont⟩
  refine ⟨Γ, ?_, ?_, (fun θ => (hIn θ).2), ?_⟩
  · simp only [Γ, ContinuousMap.coe_mk, inner, rootCurve_zero]
  · simp only [Γ, ContinuousMap.coe_mk, inner, rootCurve_one, mul_assoc]
  · intro θ
    have hχInv : χ (Γ θ) = inner θ := χ.right_inv (hIn θ).1
    have hValue : F (Γ θ) = t + (χ (Γ θ)) ^ n :=
      (sub_eq_iff_eq_add.mp (hPower _ (hIn θ).2).symm).trans (add_comm _ _)
    rw [hValue, hχInv]
    change t + ((r : ℂ) * rootCurve n a θ) ^ n = _
    rw [mul_pow, rootCurve_pow n hn a ha]
    rfl

/-- Exact actual-monodromy endpoint transport from a continuous plane lift.
The range condition is a membership condition in the actual embedded total
space, not an assumed monodromy or cycle computation. -/
theorem monodromy_endpoint_of_embedded_lift {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : Topology.IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (x : X) (γ : Path x x) (a : p ⁻¹' {x}) (Γ : C(unitInterval, ℂ))
    (hRange : ∀ θ, Γ θ ∈ range embed) (hStart : Γ 0 = embed a.val)
    (hProjection : ∀ θ, F (Γ θ) = base (γ θ)) :
    embed ((hp.monodromyPerm x (FundamentalGroup.fromPath (.mk γ)) a).val) = Γ 1 := by
  choose lift hLift using hRange
  have hCont : Continuous lift := hEmbed.continuous_iff.mpr (by
    have heq : embed ∘ lift = Γ := funext hLift
    rw [heq]
    exact Γ.continuous)
  let lifted : C(unitInterval, E) := ⟨lift, hCont⟩
  have hLifted : p ∘ lifted = γ := by
    funext θ
    apply hBase
    change base (p (lift θ)) = base (γ θ)
    rw [hComm, hLift, hProjection]
  have hZero : lifted 0 = a.val := hEmbed.injective ((hLift 0).trans hStart)
  have hM := hp.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := lifted) hLifted hZero
  have hVal := congrArg embed hM
  change embed ((hp.monodromyPerm x (FundamentalGroup.fromPath (.mk γ)) a).val) = _ at hVal
  exact hVal.trans (hLift 1)

end NLALocalPowerChartLoops

end

/-! Exact global cycle charge from exhaustive disjoint invariant finite sheet blocks. -/

noncomputable section

namespace NLAEquivariantCycles

open Equiv Set
open scoped BigOperators Classical

def cycleCharge {α : Type*} [Fintype α] (σ : Perm α) : ℕ := by
  classical
  exact ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)

theorem cycleCharge_one {α : Type*} [Fintype α] : cycleCharge (1 : Perm α) = 0 := by
  classical
  simp [cycleCharge]

theorem cycleCharge_of_isCycle {α : Type*} [Fintype α] (σ : Perm α) (hσ : σ.IsCycle) :
    cycleCharge σ = σ.support.card - 1 := by
  classical
  simp only [cycleCharge, hσ.cycleFactorsFinset_eq_singleton, Finset.sum_singleton]

theorem exists_moved_of_ne_one {α : Type*} (σ : Perm α) (hσ : σ ≠ 1) :
    ∃ a : α, σ a ≠ a := by
  classical
  by_contra h
  apply hσ
  apply Equiv.ext
  intro a
  by_contra ha
  exact h ⟨a, ha⟩

theorem isCycle_of_isCycleOn_univ_of_ne_one {α : Type*} (σ : Perm α)
    (hOn : σ.IsCycleOn univ) (hσ : σ ≠ 1) : σ.IsCycle := by
  obtain ⟨a, ha⟩ := exists_moved_of_ne_one σ hσ
  exact ⟨a, ha, fun {b} _ => hOn.2 (by trivial) (by trivial)⟩

theorem support_eq_univ_of_isCycleOn_univ_of_ne_one {α : Type*} [Fintype α]
    (σ : Perm α) (hOn : σ.IsCycleOn univ) (hσ : σ ≠ 1) : σ.support = Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := exists_moved_of_ne_one σ hσ
  have hNontrivial : (univ : Set α).Nontrivial := ⟨σ a, trivial, a, trivial, ha⟩
  ext b
  simp only [Perm.mem_support, Finset.mem_univ, iff_true]
  exact hOn.apply_ne hNontrivial (by trivial)

theorem card_le_one_of_isCycleOn_univ_one {α : Type*} [Fintype α]
    (hOn : (1 : Perm α).IsCycleOn univ) : Fintype.card α ≤ 1 := by
  have hSub : (univ : Set α).Subsingleton := Perm.isCycleOn_one.mp hOn
  letI : Subsingleton α := ⟨fun a b => hSub (by trivial) (by trivial)⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

theorem viaEmbedding_support {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (L : α ↪ β) : (σ.viaEmbedding L).support = σ.support.map L := by
  classical
  ext b
  rw [Perm.mem_support, Finset.mem_map]
  constructor
  · intro hb
    have hbRange : b ∈ range L := by
      by_contra hNot
      exact hb (Perm.viaEmbedding_apply_of_notMem σ L b hNot)
    obtain ⟨a, rfl⟩ := hbRange
    refine ⟨a, ?_, rfl⟩
    apply Perm.mem_support.mpr
    intro ha
    exact hb (by rw [Perm.viaEmbedding_apply, ha])
  · rintro ⟨a, ha, rfl⟩
    rw [Perm.viaEmbedding_apply]
    intro hEq
    exact (Perm.mem_support.mp ha) (L.injective hEq)

theorem viaEmbedding_support_card {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (L : α ↪ β) : (σ.viaEmbedding L).support.card = σ.support.card := by
  classical
  rw [viaEmbedding_support, Finset.card_map]

theorem viaEmbedding_support_subset_range {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (L : α ↪ β) (b : β) (hb : b ∈ (σ.viaEmbedding L).support) : b ∈ range L := by
  classical
  rw [viaEmbedding_support] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨a, rfl⟩

theorem viaEmbedding_isCycle {α β : Type*} (σ : Perm α) (L : α ↪ β)
    (hσ : σ.IsCycle) : (σ.viaEmbedding L).IsCycle := by
  classical
  exact hσ.extendDomain (Equiv.ofInjective L L.injective)

theorem viaEmbedding_mem_cycleFactors {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (τ : Perm β) (L : α ↪ β) (hσ : σ.IsCycle)
    (hComm : ∀ a, τ (L a) = L (σ a)) : σ.viaEmbedding L ∈ τ.cycleFactorsFinset := by
  classical
  apply Perm.mem_cycleFactorsFinset_iff.mpr
  refine ⟨viaEmbedding_isCycle σ L hσ, ?_⟩
  intro b hb
  rw [viaEmbedding_support] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  rw [Perm.viaEmbedding_apply]
  exact (hComm a).symm

theorem cycleCharge_viaEmbedding_cyclic_block {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (L : α ↪ β) (hOn : σ.IsCycleOn univ) :
    cycleCharge (σ.viaEmbedding L) = Fintype.card α - 1 := by
  classical
  by_cases hσ : σ = 1
  · subst σ
    have hId : (1 : Perm α).viaEmbedding L = 1 := by
      simpa only [Perm.viaEmbeddingHom_apply] using (Perm.viaEmbeddingHom L).map_one
    rw [hId, cycleCharge_one]
    exact (Nat.sub_eq_zero_of_le (card_le_one_of_isCycleOn_univ_one hOn)).symm
  · rw [cycleCharge_of_isCycle _ (viaEmbedding_isCycle σ L
      (isCycle_of_isCycleOn_univ_of_ne_one σ hOn hσ)), viaEmbedding_support_card,
      support_eq_univ_of_isCycleOn_univ_of_ne_one σ hOn hσ, Finset.card_univ]

theorem embedded_factors_injective {ι β : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [Fintype β] (σ : ∀ i, Perm (A i)) (L : ∀ i, A i ↪ β)
    (hOn : ∀ i, (σ i).IsCycleOn univ)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    Set.InjOn (fun i => (σ i).viaEmbedding (L i)) {i | σ i ≠ 1} := by
  classical
  intro i hi j hj hij
  change (σ i).viaEmbedding (L i) = (σ j).viaEmbedding (L j) at hij
  by_contra hne
  have hCi := viaEmbedding_isCycle (σ i) (L i)
    (isCycle_of_isCycleOn_univ_of_ne_one (σ i) (hOn i) hi)
  obtain ⟨b, hb⟩ := hCi.nonempty_support
  have hbJ : b ∈ ((σ j).viaEmbedding (L j)).support := by rw [← hij]; exact hb
  exact Set.disjoint_left.mp (hDisj i j hne)
    (viaEmbedding_support_subset_range (σ i) (L i) b hb)
    (viaEmbedding_support_subset_range (σ j) (L j) b hbJ)

/-- Exhaustion is used only as an actual sheet-cover hypothesis. Every actual
global cycle factor is then identified with one of the nonidentity blocks. -/
theorem global_factor_is_embedded {ι β : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [Fintype β] (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hOn : ∀ i, (σ i).IsCycleOn univ) (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b : β, ∃ i a, L i a = b) (c : Perm β) (hc : c ∈ τ.cycleFactorsFinset) :
    ∃ i, σ i ≠ 1 ∧ c = (σ i).viaEmbedding (L i) := by
  classical
  obtain ⟨b, hb⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  obtain ⟨i, a, rfl⟩ := hCover b
  have hMoved : τ (L i a) ≠ L i a := by
    intro hFix
    exact (Perm.mem_support.mp hb) (((Perm.mem_cycleFactorsFinset_iff.mp hc).2 _ hb).trans hFix)
  have hLocalMoved : σ i a ≠ a := by
    intro hFix
    exact hMoved ((hComm i a).trans (congrArg (L i) hFix))
  have hi : σ i ≠ 1 := by intro hId; exact hLocalMoved (by rw [hId]; rfl)
  have hFactor := viaEmbedding_mem_cycleFactors (σ i) τ (L i)
    (isCycle_of_isCycleOn_univ_of_ne_one (σ i) (hOn i) hi) (hComm i)
  have hbBlock : L i a ∈ ((σ i).viaEmbedding (L i)).support := by
    rw [Perm.mem_support, Perm.viaEmbedding_apply]
    intro hEq
    exact hLocalMoved ((L i).injective hEq)
  refine ⟨i, hi, ?_⟩
  exact ((Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff τ c hc (L i a)).mpr hb).trans
    (((Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff τ _ hFactor (L i a)).mpr hbBlock).symm)

theorem cycleFactorsFinset_eq_image_exhaustive {ι β : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hOn : ∀ i, (σ i).IsCycleOn univ) (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b : β, ∃ i a, L i a = b) :
    τ.cycleFactorsFinset = (Finset.univ.filter (fun i => σ i ≠ 1)).image
      (fun i => (σ i).viaEmbedding (L i)) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨i, hi, rfl⟩ := global_factor_is_embedded σ τ L hOn hComm hCover c hc
    exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
  · intro hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact viaEmbedding_mem_cycleFactors (σ i) τ (L i)
      (isCycle_of_isCycleOn_univ_of_ne_one (σ i) (hOn i) (Finset.mem_filter.mp hi).2) (hComm i)

/-- Exact charge identity, with both directions and no missing-cycle premise.
Empty and singleton blocks contribute zero; source sheets are positive blocks. -/
theorem cycleCharge_exhaustive_blocks {ι β : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hOn : ∀ i, (σ i).IsCycleOn univ) (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b : β, ∃ i a, L i a = b)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    cycleCharge τ = ∑ i, (Fintype.card (A i) - 1) := by
  classical
  let I := Finset.univ.filter (fun i => σ i ≠ 1)
  have hInj := embedded_factors_injective σ L hOn hDisj
  have hImageSum :
      (∑ c ∈ I.image (fun i => (σ i).viaEmbedding (L i)), (c.support.card - 1)) =
        ∑ i ∈ I, (((σ i).viaEmbedding (L i)).support.card - 1) := by
    apply Finset.sum_image
    intro i hi j hj hij
    exact hInj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
  rw [cycleCharge, cycleFactorsFinset_eq_image_exhaustive σ τ L hOn hComm hCover]
  change (∑ c ∈ I.image (fun i => (σ i).viaEmbedding (L i)), (c.support.card - 1)) = _
  rw [hImageSum]
  calc
    (∑ i ∈ I, (((σ i).viaEmbedding (L i)).support.card - 1)) =
        ∑ i ∈ I, (Fintype.card (A i) - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [viaEmbedding_support_card,
        support_eq_univ_of_isCycleOn_univ_of_ne_one (σ i) (hOn i) (Finset.mem_filter.mp hi).2,
        Finset.card_univ]
    _ = ∑ i, (Fintype.card (A i) - 1) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hNot
      have hId : σ i = 1 := by
        by_contra hne
        exact hNot (Finset.mem_filter.mpr ⟨hi, hne⟩)
      exact Nat.sub_eq_zero_of_le (card_le_one_of_isCycleOn_univ_one (hId ▸ hOn i))

end NLAEquivariantCycles

end

/-! Exact exhaustive block charge for the actual positive or negative power-map monodromy. -/

noncomputable section

namespace NLAActualPowerBlocks

open Equiv Set NLAPowerMapMonodromy NLAEquivariantCycles
open scoped BigOperators Classical

def signedPowerMonodromy (n : ℕ) (hn : n ≠ 0) (reverse : Bool) : Perm (PowerFiber n) :=
  if reverse then (powerMonodromy n hn)⁻¹ else powerMonodromy n hn

theorem signedPowerMonodromy_isCycleOn (n : ℕ) (hn : n ≠ 0) (reverse : Bool) :
    (signedPowerMonodromy n hn reverse).IsCycleOn univ := by
  cases reverse
  · exact powerMonodromy_isCycleOn_univ n hn
  · exact (powerMonodromy_isCycleOn_univ n hn).inv

theorem signedPowerMonodromy_eq_actual_loop (n : ℕ) (hn : n ≠ 0) (reverse : Bool) :
    signedPowerMonodromy n hn reverse =
      (powerMap_isCoveringMap n hn).monodromyPerm puncturedOne
        (if reverse then unitCircleClass⁻¹ else unitCircleClass) := by
  cases reverse
  · rfl
  · simp only [signedPowerMonodromy, ite_true, map_inv, powerMonodromy]

/-- No local-cycle premise appears: each block permutation is the actual
positive or negative power-map loop monodromy computed in the checked module.
The embeddings, intertwining and exhaustion are geometric application data. -/
theorem actual_power_block_charge {ι β : Type*} [Fintype ι] [Fintype β]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (reverse : ι → Bool)
    (τ : Perm β) (L : ∀ i, PowerFiber (n i) ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i (signedPowerMonodromy (n i) (hn i) (reverse i) a))
    (hCover : ∀ b : β, ∃ i a, L i a = b)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    cycleCharge τ = ∑ i, (n i - 1) := by
  letI : ∀ i, Fintype (PowerFiber (n i)) :=
    fun i => Fintype.ofEquiv (Fin (n i)) (rootFiberEquiv (n i) (hn i))
  have hMain := cycleCharge_exhaustive_blocks
    (fun i => signedPowerMonodromy (n i) (hn i) (reverse i)) τ L
    (fun i => signedPowerMonodromy_isCycleOn (n i) (hn i) (reverse i)) hComm hCover hDisj
  calc
    cycleCharge τ = ∑ i, (Fintype.card (PowerFiber (n i)) - 1) := hMain
    _ = ∑ i, (n i - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Nat.card_eq_fintype_card, powerFiber_nat_card (n i) (hn i)]

theorem actual_positive_power_block_charge {ι β : Type*} [Fintype ι] [Fintype β]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (τ : Perm β) (L : ∀ i, PowerFiber (n i) ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i (powerMonodromy (n i) (hn i) a))
    (hCover : ∀ b : β, ∃ i a, L i a = b)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    cycleCharge τ = ∑ i, (n i - 1) :=
  actual_power_block_charge n hn (fun _ => false) τ L hComm hCover hDisj

/-- Direct actual-cover formulation: the local intertwining data mentions only
the kernel-defined monodromy of the positive or negative unit-circle loop. -/
theorem actual_signed_loop_block_charge {ι β : Type*} [Fintype ι] [Fintype β]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (reverse : ι → Bool)
    (τ : Perm β) (L : ∀ i, PowerFiber (n i) ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i
      ((powerMap_isCoveringMap (n i) (hn i)).monodromyPerm puncturedOne
        (if reverse i then unitCircleClass⁻¹ else unitCircleClass) a))
    (hCover : ∀ b : β, ∃ i a, L i a = b)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    cycleCharge τ = ∑ i, (n i - 1) := by
  apply actual_power_block_charge n hn reverse τ L _ hCover hDisj
  intro i a
  rw [signedPowerMonodromy_eq_actual_loop]
  exact hComm i a

end NLAActualPowerBlocks

end

/-! Constructed power-root fiber equivalences on one common punctured neighborhood for varying orders. -/

noncomputable section

namespace NLAChartFiberBlocks

open Set NLAPowerMapMonodromy

theorem exists_chart_fiber_equiv (F : ℂ → ℂ) (χ : OpenPartialHomeomorph ℂ ℂ)
    (V : Set ℂ) (hVSource : V ⊆ χ.source) (t b ξ : ℂ) (n : ℕ) (hn : n ≠ 0)
    (hξ : ξ ≠ 0) (hξPow : ξ ^ n = b)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t)
    (hTarget : ∀ a : ℂ, a ^ n = 1 → ξ * a ∈ χ.target ∧ χ.symm (ξ * a) ∈ V) :
    ∃ e : PowerFiber n ≃ {z : ℂ // z ∈ V ∧ F z = t + b},
      ∀ a, (e a).val = χ.symm (ξ * a.val.val) := by
  let f : PowerFiber n → {z : ℂ // z ∈ V ∧ F z = t + b} := fun a =>
    ⟨χ.symm (ξ * a.val.val), (hTarget _ (powerFiber_pow n a)).2, by
      have hχ := χ.right_inv (hTarget _ (powerFiber_pow n a)).1
      have h := hPower _ (hTarget _ (powerFiber_pow n a)).2
      rw [hχ, mul_pow, hξPow, powerFiber_pow n a, mul_one] at h
      exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)⟩
  have hInjective : Function.Injective f := by
    intro a a' h
    have hχ := congrArg (fun z : {z : ℂ // z ∈ V ∧ F z = t + b} => χ z.val) h
    change χ (χ.symm (ξ * a.val.val)) = χ (χ.symm (ξ * a'.val.val)) at hχ
    rw [χ.right_inv (hTarget _ (powerFiber_pow n a)).1,
      χ.right_inv (hTarget _ (powerFiber_pow n a')).1] at hχ
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hξ hχ))
  have hSurjective : Function.Surjective f := by
    intro z
    have hχPow : (χ z.val) ^ n = b := by
      rw [hPower _ z.property.1, z.property.2, add_sub_cancel_left]
    have hb : b ≠ 0 := hξPow ▸ pow_ne_zero n hξ
    have hAPow : (χ z.val / ξ) ^ n = 1 := by
      rw [div_pow, hχPow, hξPow, div_self hb]
    have hANe : χ z.val / ξ ≠ 0 := by
      intro ha
      rw [ha, zero_pow hn] at hAPow
      exact zero_ne_one hAPow
    let a : PowerFiber n := ⟨⟨χ z.val / ξ, hANe⟩, by
      apply Subtype.ext
      exact hAPow⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change χ.symm (ξ * (χ z.val / ξ)) = z.val
    rw [mul_div_cancel₀ _ hξ, χ.left_inv (hVSource z.property.1)]
  exact ⟨Equiv.ofBijective f ⟨hInjective, hSurjective⟩, fun _ => rfl⟩

theorem exists_small_chart_fiber_equivs (F : ℂ → ℂ) (χ : OpenPartialHomeomorph ℂ ℂ)
    (w t : ℂ) (n : ℕ) (hn : n ≠ 0) (hwχ : w ∈ χ.source) (hχw : χ w = 0)
    (V : Set ℂ) (hV : IsOpen V) (hwV : w ∈ V) (hVSource : V ⊆ χ.source)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℂ, ξ ≠ 0 → ‖ξ‖ < δ →
      ∃ e : PowerFiber n ≃ {z : ℂ // z ∈ V ∧ F z = t + ξ ^ n},
        ∀ a, (e a).val = χ.symm (ξ * a.val.val) := by
  obtain ⟨δ, hδ, hTarget⟩ := NLALocalPowerChartLoops.exists_chart_target_radius
    χ w hwχ hχw V hV hwV
  refine ⟨δ, hδ, ?_⟩
  intro ξ hξ hNorm
  apply exists_chart_fiber_equiv F χ V hVSource t (ξ ^ n) ξ n hn hξ rfl hPower
  intro a ha
  apply hTarget
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one ha hn, mul_one]
  exact hNorm

theorem exists_uniform_positive_radius {ι : Type*} [Finite ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ d i := by
  classical
  letI := Fintype.ofFinite ι
  have hFinite : ∀ s : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε, hε, hεs⟩ := ih
      refine ⟨min ε (d i), lt_min hε (hd i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε, hε, hAll⟩ := hFinite Finset.univ
  exact ⟨ε, hε, fun i => hAll i (Finset.mem_univ i)⟩

/-- One entire punctured base ball works for all finitely many local orders.
Roots are constructed by algebraic closedness, with their smallness derived
from the norm of their powers; the orders need not be equal. -/
theorem exists_uniform_small_roots {ι : Type*} [Finite ι]
    (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℂ, b ≠ 0 → ‖b‖ < ε →
      ∃ ξ : ι → ℂ, ∀ i, ξ i ≠ 0 ∧ (ξ i) ^ n i = b ∧ ‖ξ i‖ < δ i := by
  obtain ⟨ε, hε, hεAll⟩ := exists_uniform_positive_radius
    (fun i => δ i ^ n i) (fun i => pow_pos (hδ i) _)
  refine ⟨ε, hε, ?_⟩
  intro b hb hNorm
  choose ξ hPow using fun i => IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero (hn i))
  refine ⟨ξ, fun i => ⟨?_, hPow i, ?_⟩⟩
  · intro hz
    have h := hPow i
    rw [hz, zero_pow (hn i)] at h
    exact hb h.symm
  · by_contra hSmall
    have hLe := pow_le_pow_left₀ (hδ i).le (le_of_not_gt hSmall) (n i)
    have hNormPow : ‖ξ i‖ ^ n i = ‖b‖ := by rw [← norm_pow, hPow i]
    exact (not_le_of_gt (hNorm.trans_le (hεAll i))) (hLe.trans_eq hNormPow)

theorem exists_uniform_chart_fiber_equivs {ι : Type*} [Finite ι]
    (F : ℂ → ℂ) (t : ℂ) (χ : ι → OpenPartialHomeomorph ℂ ℂ)
    (w : ι → ℂ) (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (hSource : ∀ i, w i ∈ (χ i).source) (hCenter : ∀ i, χ i (w i) = 0)
    (V : ι → Set ℂ) (hV : ∀ i, IsOpen (V i)) (hwV : ∀ i, w i ∈ V i)
    (hVSource : ∀ i, V i ⊆ (χ i).source)
    (hPower : ∀ i z, z ∈ V i → (χ i z) ^ n i = F z - t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℂ, b ≠ 0 → ‖b‖ < ε →
      ∃ ξ : ι → ℂ, (∀ i, ξ i ≠ 0 ∧ (ξ i) ^ n i = b) ∧
      ∃ e : ∀ i, PowerFiber (n i) ≃ {z : ℂ // z ∈ V i ∧ F z = t + b},
        ∀ i a, (e i a).val = (χ i).symm (ξ i * a.val.val) := by
  choose δ hδ hEquiv using fun i => exists_small_chart_fiber_equivs
    F (χ i) (w i) t (n i) (hn i) (hSource i) (hCenter i)
      (V i) (hV i) (hwV i) (hVSource i) (hPower i)
  obtain ⟨ε, hε, hRoots⟩ := exists_uniform_small_roots n hn δ hδ
  refine ⟨ε, hε, ?_⟩
  intro b hb hNorm
  obtain ⟨ξ, hξ⟩ := hRoots b hb hNorm
  have hEquivs : ∀ i, ∃ e : PowerFiber (n i) ≃ {z : ℂ // z ∈ V i ∧ F z = t + b},
      ∀ a, (e a).val = (χ i).symm (ξ i * a.val.val) := by
    intro i
    have h := hEquiv i (ξ i) (hξ i).1 (hξ i).2.2
    rw [(hξ i).2.1] at h
    exact h
  choose e he using hEquivs
  exact ⟨ξ, fun i => ⟨(hξ i).1, (hξ i).2.1⟩, e, he⟩

end NLAChartFiberBlocks

end

/-! Derived exhaustive disjoint nearby global-fiber embeddings from actual properness and power charts. -/

noncomputable section

namespace NLAProperChartBlocks

open Set Topology NLAPowerMapMonodromy

theorem exists_fiber_embedding {E A : Type*} (embed : E ↪ ℂ)
    (f : E → ℂ) (F : ℂ → ℂ) (hComm : ∀ z, f z = F (embed z))
    (S : Set E) (y : ℂ)
    (e : A ≃ {z : ℂ // z ∈ embed '' S ∧ F z = y}) :
    ∃ L : A ↪ f ⁻¹' {y},
      (∀ a, embed (L a).val = (e a).val) ∧
      range L = {z : f ⁻¹' {y} | z.val ∈ S} := by
  classical
  choose point hPoint hEq using fun a => (e a).property.1
  let L : A ↪ f ⁻¹' {y} := {
    toFun := fun a => ⟨point a, by
      change f (point a) = y
      rw [hComm, hEq]
      exact (e a).property.2⟩
    inj' := by
      intro a b h
      apply e.injective
      apply Subtype.ext
      have hp := congrArg Subtype.val h
      change point a = point b at hp
      rw [← hEq a, ← hEq b, hp] }
  refine ⟨L, hEq, ?_⟩
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact hPoint a
  · intro hz
    let v : {z : ℂ // z ∈ embed '' S ∧ F z = y} :=
      ⟨embed z.val, ⟨z.val, hz, rfl⟩, by rw [← hComm]; exact z.property⟩
    refine ⟨e.symm v, ?_⟩
    apply Subtype.ext
    apply embed.injective
    change embed (point (e.symm v)) = embed z.val
    rw [hEq]
    exact congrArg Subtype.val (e.apply_symm_apply v)

/-- The proper-map and finite-fiber hypotheses derive a common neighborhood
and exhaustive disjoint actual sheet blocks. No nearby-sheet exhaustion or
global fiber decomposition is a supplied premise. -/
theorem exists_exhaustive_chart_blocks {E : Type*} [MetricSpace E]
    (embed : E ↪ ℂ) (hEmbed : IsOpenEmbedding embed)
    (f : E → ℂ) (hf : IsProperMap f) (F : ℂ → ℂ)
    (hComm : ∀ z, f z = F (embed z))
    (t : ℂ) (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t} = C)
    (χ : E → OpenPartialHomeomorph ℂ ℂ) (n : E → ℕ)
    (V : E → Set ℂ)
    (hn : ∀ c ∈ C, n c ≠ 0)
    (hV : ∀ c ∈ C, IsOpen (V c)) (hCenter : ∀ c ∈ C, embed c ∈ V c)
    (hVSource : ∀ c ∈ C, V c ⊆ (χ c).source)
    (hZero : ∀ c ∈ C, χ c (embed c) = 0)
    (hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = F z - t) :
    let U : E → Set E := fun c => embed ⁻¹' V c
    let S : E → Set E := NLAProperFiberCharts.disjointChart C U
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : ℂ, b ≠ 0 → ‖b‖ < ε →
      ∃ ξ : C → ℂ, (∀ c, ξ c ≠ 0 ∧ ξ c ^ n c.val = b) ∧
      ∃ L : ∀ c : C, PowerFiber (n c.val) ↪ f ⁻¹' {t + b},
        (∀ c a, embed (L c a).val = (χ c.val).symm (ξ c * a.val.val)) ∧
        (∀ c, range (L c) = {z : f ⁻¹' {t + b} | z.val ∈ S c.val}) ∧
        (∀ z : f ⁻¹' {t + b}, ∃ c a, L c a = z) ∧
        ∀ c d : C, c ≠ d → Disjoint (range (L c)) (range (L d)) := by
  classical
  dsimp only
  let U : E → Set E := fun c => embed ⁻¹' V c
  let S : E → Set E := NLAProperFiberCharts.disjointChart C U
  let P : C → Set ℂ := fun c => embed '' S c.val
  letI : Fintype C := hC.fintype
  have hU : ∀ c ∈ C, IsOpen (U c) :=
    fun c hc => (hV c hc).preimage hEmbed.continuous
  have hCenters : ∀ c ∈ C, c ∈ U c := hCenter
  have hP : ∀ c : C, IsOpen (P c) := fun c =>
    hEmbed.isOpenMap _ (NLAProperFiberCharts.disjointChart_open C hC U c.val (hU _ c.property))
  have hMem : ∀ c : C, embed c.val ∈ P c := fun c =>
    ⟨c.val, NLAProperFiberCharts.disjointChart_self_mem C U c.val (hCenter _ c.property), rfl⟩
  have hSubset : ∀ c : C, P c ⊆ V c.val := by
    intro c z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact NLAProperFiberCharts.disjointChart_subset C U c.val hx
  obtain ⟨ε₁, hε₁, hEquivs⟩ := NLAChartFiberBlocks.exists_uniform_chart_fiber_equivs
    F t (fun c : C => χ c.val) (fun c : C => embed c.val) (fun c : C => n c.val)
    (fun c => hn _ c.property)
    (fun c => hVSource _ c.property (hCenter _ c.property))
    (fun c => hZero _ c.property) P hP hMem
    (fun c => (hSubset c).trans (hVSource _ c.property))
    (fun c z hz => hPower _ c.property z (hSubset c hz))
  obtain ⟨W, hW, htW, hExhaust⟩ := NLAProperFiberCharts.properMap_finite_chart_exhaustion
    f hf t C hC hFiber U hU hCenters
  obtain ⟨ε₂, hε₂, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds htW)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro b hb hNorm
  obtain ⟨ξ, hξ, e, he⟩ := hEquivs b hb (hNorm.trans_le (min_le_left _ _))
  choose L hL hRange using fun c : C => exists_fiber_embedding embed f F hComm
    (S c.val) (t + b) (e c)
  refine ⟨ξ, hξ, L, ?_, hRange, ?_, ?_⟩
  · intro c a
    exact (hL c a).trans (he c a)
  · intro z
    have hzW : f z.val ∈ W := by
      rw [show f z.val = t + b from z.property]
      apply hBall
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using
        hNorm.trans_le (min_le_right _ _)
    obtain ⟨c, hc, _⟩ := hExhaust z.val hzW
    have hzRange : z ∈ range (L c) := by rw [hRange]; exact hc
    obtain ⟨a, ha⟩ := hzRange
    exact ⟨c, a, ha⟩
  · intro c d hcd
    rw [hRange c, hRange d]
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    exact Set.disjoint_left.mp
      (NLAProperFiberCharts.disjointChart_pairwise_disjoint C U c.val d.val
        c.property d.property (fun h => hcd (Subtype.ext h))) hzc hzd

end NLAProperChartBlocks

end

/-! Constructed actual finite-puncture atlas charts and transitive transition subgroup. -/

noncomputable section

namespace NLAPuncturedAtlasTransitivity

open Set Topology NLACoverTransition NLACoverChartGluing NLAClopenOrbitGluing
  NLASlitPlane NLASlitStripCover NLAPuncturedPlaneAtlas NLAGenericPlaneCoordinates

abbrev Punctured (C : Set ℂ) := {z : ℂ // z ∉ C}

variable {E : Type*} [TopologicalSpace E]

def projection {C : Set ℂ} (f : E → Punctured C) : E → ℂ := fun z => (f z).val

theorem projection_continuous {C : Set ℂ} (f : E → Punctured C) (hf : IsCoveringMap f) :
    Continuous (projection f) := continuous_subtype_val.comp hf.continuous

theorem projection_coveringOn (C : Set ℂ) (hC : C.Finite) (f : E → Punctured C) (hf : IsCoveringMap f) :
    IsCoveringMapOn (projection f) Cᶜ := by
  intro z hz
  exact ((hf ⟨z, hz⟩).subtypeVal_comp (Cᶜ) hC.isClosed.isOpen_compl).to_isEvenlyCovered_preimage

theorem projection_restrict_covering (C : Set ℂ) (hC : C.Finite) (f : E → Punctured C)
    (hf : IsCoveringMap f) (S : Set ℂ) (hS : S ⊆ Cᶜ) :
    IsCoveringMap (S.restrictPreimage (projection f)) :=
  ((projection_coveringOn C hC f hf).mono hS).isCoveringMap_restrictPreimage

/-- Canonical homeomorphism from the actual original covering fibre to the
same fibre in a restricted chart. No fibre cardinality or labeling is supplied. -/
def fiberRestrictionHomeomorph {C : Set ℂ} (f : E → Punctured C) (b : Punctured C) (S : Set ℂ) (hb : b.val ∈ S) :
    (f ⁻¹' {b}) ≃ₜ ((S.restrictPreimage (projection f)) ⁻¹' {(⟨b.val, hb⟩ : S)}) where
  toFun a := by
    have ha : f a.val = b := a.property
    have hav : projection f a.val = b.val := congrArg (fun z : Punctured C => z.val) ha
    refine ⟨⟨a.val, ?_⟩, Subtype.ext hav⟩
    change projection f a.val ∈ S
    rw [hav]
    exact hb
  invFun a := by
    have ha : S.restrictPreimage (projection f) a.val = (⟨b.val, hb⟩ : S) := a.property
    have hav : projection f a.val.val = b.val := congrArg (fun z : S => z.val) ha
    exact ⟨a.val.val, Subtype.ext hav⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def actualFiberChart {C : Set ℂ} (f : E → Punctured C) (b : Punctured C) (S : Set ℂ)
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] (hb : b.val ∈ S)
    (hCover : IsCoveringMap (S.restrictPreimage (projection f))) :
    CoverChart (projection f) S (f ⁻¹' {b}) where
  homeomorph := ((fiberRestrictionHomeomorph f b S hb).prodCongr (Homeomorph.refl S)).trans
    (chartOfSimplyConnected S hCover ⟨b.val, hb⟩).homeomorph
  projects z := (chartOfSimplyConnected S hCover ⟨b.val, hb⟩).projects
    (fiberRestrictionHomeomorph f b S hb z.1, z.2)

theorem complex_locallyPathConnected : LocallyPathConnectedSpace ℂ :=
  LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)

def slitChart (C : Set ℂ) (hC : C.Finite) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) : CoverChart (projection f) (slitPlane C) (f ⁻¹' {b}) := by
  letI := finite_slitDomain_simplyConnected C hC
  letI := complex_locallyPathConnected
  letI := (finite_slitPlane_open C hC).locallyPathConnectedSpace
  exact actualFiberChart f b (slitPlane C) hb
    (projection_restrict_covering C hC f hf _ (slitPlane_subset_punctured C))

def centerValue (c : ℂ) : ℂ := ⟨c.re + 1, c.im⟩
def lowerValue (c : ℂ) (ε : ℝ) : ℂ := ⟨c.re + 1, c.im - ε / 2⟩
def upperValue (c : ℂ) (ε : ℝ) : ℂ := ⟨c.re + 1, c.im + ε / 2⟩

theorem centerValue_mem (c : ℂ) (ε : ℝ) (hε : 0 < ε) : centerValue c ∈ strip c ε := by
  dsimp [centerValue, strip]
  constructor
  · linarith
  · constructor <;> linarith

theorem lowerValue_mem (c : ℂ) (ε : ℝ) (hε : 0 < ε) : lowerValue c ε ∈ lowerSide c ε := by
  dsimp [lowerValue, lowerSide]
  constructor
  · linarith
  · constructor <;> linarith

theorem upperValue_mem (c : ℂ) (ε : ℝ) (hε : 0 < ε) : upperValue c ε ∈ upperSide c ε := by
  dsimp [upperValue, upperSide]
  constructor
  · linarith
  · constructor <;> linarith

def stripCenter (C : Set ℂ) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε) (c : C) : Punctured C :=
  ⟨centerValue c.val, strip_excludes_punctures C ε hε hSep c.val c.property (centerValue_mem c.val ε hε)⟩

def stripChart (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (c : C) :
    CoverChart (projection f) (strip c.val ε) (f ⁻¹' {stripCenter C ε hε hSep c}) := by
  letI := strip_contractible c.val ε hε
  letI := complex_locallyPathConnected
  letI := (strip_open c.val ε).locallyPathConnectedSpace
  exact actualFiberChart f (stripCenter C ε hε hSep c) (strip c.val ε) (centerValue_mem c.val ε hε)
    (projection_restrict_covering C hC f hf _ (strip_excludes_punctures C ε hε hSep c.val c.property))

def lowerOverlap (C : Set ℂ) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε) (c : C) :
    (slitPlane C ∩ strip c.val ε : Set ℂ) :=
  ⟨lowerValue c.val ε, by
    rw [slit_strip_intersection C ε hε hSep c.val c.property]
    exact Or.inl (lowerValue_mem c.val ε hε)⟩

def upperOverlap (C : Set ℂ) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε) (c : C) :
    (slitPlane C ∩ strip c.val ε : Set ℂ) :=
  ⟨upperValue c.val ε, by
    rw [slit_strip_intersection C ε hε hSep c.val c.property]
    exact Or.inr (upperValue_mem c.val ε hε)⟩

theorem overlap_preconnected (S T W : Set ℂ) (hW : IsPreconnected W) (hSub : W ⊆ S ∩ T) :
    IsPreconnected (Subtype.val ⁻¹' W : Set (S ∩ T : Set ℂ)) := by
  have hImage : Subtype.val '' (Subtype.val ⁻¹' W : Set (S ∩ T : Set ℂ)) = W := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, hSub hz⟩, hz, rfl⟩
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [hImage]
  exact hW

theorem lowerOverlap_preconnected (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (c : C) :
    IsPreconnected (Subtype.val ⁻¹' lowerSide c.val ε : Set (slitPlane C ∩ strip c.val ε : Set ℂ)) := by
  apply overlap_preconnected _ _ _ (lowerSide_convex c.val ε).isPreconnected
  intro z hz
  rw [slit_strip_intersection C ε hε hSep c.val c.property]
  exact Or.inl hz

theorem upperOverlap_preconnected (C : Set ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (c : C) :
    IsPreconnected (Subtype.val ⁻¹' upperSide c.val ε : Set (slitPlane C ∩ strip c.val ε : Set ℂ)) := by
  apply overlap_preconnected _ _ _ (upperSide_convex c.val ε).isPreconnected
  intro z hz
  rw [slit_strip_intersection C ε hε hSep c.val c.property]
  exact Or.inr hz

def lowerTransition (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C) :
    (f ⁻¹' {b}) ≃ (f ⁻¹' {stripCenter C ε hε hSep c}) :=
  (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c)
    (lowerOverlap C ε hε hSep c)

def upperTransition (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C) :
    (f ⁻¹' {b}) ≃ (f ⁻¹' {stripCenter C ε hε hSep c}) :=
  (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c)
    (upperOverlap C ε hε hSep c)

def cutTransition (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C) :
    Equiv.Perm (f ⁻¹' {b}) :=
  bridgePermutation (lowerTransition C hC ε hε hSep f hf b hb c)
    (upperTransition C hC ε hε hSep f hf b hb c)

/-- Actual finite-puncture cut atlas for a fixed separated positive width.
Every chart and transition is constructed; no permutation or transitivity
witness is an input. The empty puncture set is allowed. -/
theorem fixed_atlas_transitionGroup_isPretransitive [PreconnectedSpace E]
    (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (hsurj : Function.Surjective f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) :
    MulAction.IsPretransitive (transitionGroup (cutTransition C hC ε hε hSep f hf b hb)) (f ⁻¹' {b}) := by
  letI : DiscreteTopology (f ⁻¹' {b}) := (hf b).discreteTopology_fiber
  letI : ∀ c : C, DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    fun c => (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  let default : f ⁻¹' {b} := ⟨(hsurj b).choose, (hsurj b).choose_spec⟩
  apply actual_chart_transitionGroup_isPretransitive (projection f) (projection_continuous f hf)
    (slitPlane C) (fun c : C => strip c.val ε) (slitChart C hC f hf b hb)
    (fun c => stripChart C hC ε hε hSep f hf c)
    (lowerTransition C hC ε hε hSep f hf b hb) (upperTransition C hC ε hε hSep f hf b hb)
    default ⟨b.val, hb⟩
  · intro z
    have hCover : projection f z ∈ slitPlane C ∪ ⋃ c ∈ C, strip c ε := by
      rw [← slit_strip_cover C ε hε hSep]
      exact (f z).property
    rcases hCover with hz | hz
    · exact Or.inl hz
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hcC, hcStrip⟩ := Set.mem_iUnion.mp hc
      exact Or.inr ⟨⟨c, hcC⟩, hcStrip⟩
  · exact finite_slitPlane_open C hC
  · exact fun c => strip_open c.val ε
  · intro c d hcd
    exact strip_pairwise_disjoint C ε hSep c.val d.val c.property d.property
      (fun he => hcd (Subtype.ext he))
  · intro c x
    have hSides : x.val ∈ lowerSide c.val ε ∪ upperSide c.val ε := by
      rw [← slit_strip_intersection C ε hε hSep c.val c.property]
      exact x.property
    rcases hSides with hLower | hUpper
    · left
      exact (slitChart C hC f hf b hb).transitionEquiv_constant
        (stripChart C hC ε hε hSep f hf c)
        (Subtype.val ⁻¹' lowerSide c.val ε) (lowerOverlap_preconnected C ε hε hSep c)
        x hLower (lowerOverlap C ε hε hSep c) (lowerValue_mem c.val ε hε)
    · right
      exact (slitChart C hC f hf b hb).transitionEquiv_constant
        (stripChart C hC ε hε hSep f hf c)
        (Subtype.val ⁻¹' upperSide c.val ε) (upperOverlap_preconnected C ε hε hSep c)
        x hUpper (upperOverlap C ε hε hSep c) (upperValue_mem c.val ε hε)
structure DerivedCutAtlas (C : Set ℂ) (b : ℂ) where
  parameter : ℝ
  width : ℝ
  parameter_pos : 0 < parameter
  parameter_lt_one : parameter < 1
  width_pos : 0 < width
  separated : heightsSeparated (shearHomeomorph parameter '' C) width
  baseInSlit : shearHomeomorph parameter b ∈ slitPlane (shearHomeomorph parameter '' C)

/-- The shear and width are selected from the proved finite-set construction;
they are not supplied as witnesses to the final covering theorem. -/
def derivedCutAtlas (C : Set ℂ) (hC : C.Finite) (b : ℂ) (hb : b ∉ C) : DerivedCutAtlas C b := by
  classical
  let h := exists_actual_cut_atlas C hC b hb
  let t := h.choose
  let ε := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  exact ⟨t, ε, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1.2.2.1, hs.2.2.2.1.2.1⟩

def coordinatePuncturedHomeomorph (h : ℂ ≃ₜ ℂ) (C : Set ℂ) :
    Punctured C ≃ₜ Punctured (h '' C) where
  toFun z := ⟨h z.val, by
    rintro ⟨c, hc, he⟩
    exact z.property ((h.injective he) ▸ hc)⟩
  invFun z := ⟨h.symm z.val, by
    intro hc
    exact z.property ⟨h.symm z.val, hc, h.apply_symm_apply z.val⟩⟩
  left_inv z := Subtype.ext (h.symm_apply_apply z.val)
  right_inv z := Subtype.ext (h.apply_symm_apply z.val)
  continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem covering_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : E → X) (hf : IsCoveringMap f) (h : X ≃ₜ Y) : IsCoveringMap (h ∘ f) := by
  intro y
  have hCover := (hf (h.symm y)).homeomorph_comp h
  rw [h.apply_symm_apply] at hCover
  exact hCover.to_isEvenlyCovered_preimage

/-- Transport changes base coordinates, while the actual total-space fibre
is exactly the same set of points. -/
theorem coordinate_fiber_eq (C : Set ℂ) (h : ℂ ≃ₜ ℂ) (f : E → Punctured C) (b : Punctured C) :
    ((coordinatePuncturedHomeomorph h C) ∘ f) ⁻¹' {(coordinatePuncturedHomeomorph h C) b} = f ⁻¹' {b} := by
  ext z
  change ((coordinatePuncturedHomeomorph h C) (f z) = (coordinatePuncturedHomeomorph h C) b) ↔ f z = b
  exact ⟨fun he => (coordinatePuncturedHomeomorph h C).injective he,
    fun he => congrArg (coordinatePuncturedHomeomorph h C) he⟩

/-- Fully derived atlas endpoint for any actual surjective covering of a
finitely punctured plane with connected total space. The theorem constructs
its shear, positive width, charts, and transition permutations; it assumes no
chart, permutation, generation, or transitivity witness. Empty C is allowed. -/
theorem derived_atlas_transitionGroup_isPretransitive [PreconnectedSpace E]
    (C : Set ℂ) (hC : C.Finite) (f : E → Punctured C) (hf : IsCoveringMap f)
    (hsurj : Function.Surjective f) (b : Punctured C) :
    let a := derivedCutAtlas C hC b.val b.property
    let h := coordinatePuncturedHomeomorph (shearHomeomorph a.parameter) C
    let D := shearHomeomorph a.parameter '' C
    let fD : E → Punctured D := h ∘ f
    let bD : Punctured D := h b
    MulAction.IsPretransitive (transitionGroup
      (cutTransition D (hC.image _) a.width a.width_pos a.separated fD
        (covering_homeomorph_comp f hf h) bD a.baseInSlit)) (fD ⁻¹' {bD}) := by
  let a := derivedCutAtlas C hC b.val b.property
  let h := coordinatePuncturedHomeomorph (shearHomeomorph a.parameter) C
  exact fixed_atlas_transitionGroup_isPretransitive _ (hC.image _) a.width a.width_pos a.separated
    (h ∘ f) (covering_homeomorph_comp f hf h) (h.surjective.comp hsurj) (h b) a.baseInSlit

end NLAPuncturedAtlasTransitivity

end

/-! Canonical subtype-base chart and path transport preserves actual labels and transition ratios. -/

noncomputable section

namespace NLACodomainSubtypeCharts

open Set NLACoverTransition

variable {E Y I J : Type*} [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace I] [TopologicalSpace J]

def subtypePatch (U S : Set Y) : Set U := Subtype.val ⁻¹' S

def subsetPatchHomeomorph (U S : Set Y) (hS : S ⊆ U) : S ≃ₜ subtypePatch U S where
  toFun z := ⟨⟨z.val, hS z.property⟩, z.property⟩
  invFun z := ⟨z.val.val, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem subtypePatch_isOpen (U S : Set Y) (hS : IsOpen S) : IsOpen (subtypePatch U S) :=
  hS.preimage continuous_subtype_val

theorem subtypePatch_total_preimage (U S : Set Y) (f : E → U) :
    f ⁻¹' subtypePatch U S = (Subtype.val ∘ f) ⁻¹' S := rfl

/-- Convert an actual plain-base chart for the projection to the original
subtype-valued map. The total preimage and label type stay exactly the same. -/
def restrictCodomainChart {U S : Set Y} {f : E → U}
    (χ : CoverChart (Subtype.val ∘ f) S I) (hS : S ⊆ U) :
    CoverChart f (subtypePatch U S) I where
  homeomorph := ((Homeomorph.refl I).prodCongr (subsetPatchHomeomorph U S hS).symm).trans χ.homeomorph
  projects z := Subtype.ext (χ.projects (z.1, (subsetPatchHomeomorph U S hS).symm z.2))

theorem restrictCodomainChart_point {U S : Set Y} {f : E → U}
    (χ : CoverChart (Subtype.val ∘ f) S I) (hS : S ⊆ U) (i : I) (x : S) :
    (restrictCodomainChart χ hS).point i (subsetPatchHomeomorph U S hS x) = χ.point i x := rfl

theorem restrictCodomainChart_label {U S : Set Y} {f : E → U}
    (χ : CoverChart (Subtype.val ∘ f) S I) (hS : S ⊆ U) (z : f ⁻¹' subtypePatch U S) :
    (restrictCodomainChart χ hS).label z = χ.label z := rfl

def overlapHomeomorph (U S T : Set Y) (hS : S ⊆ U) :
    (S ∩ T : Set Y) ≃ₜ (subtypePatch U S ∩ subtypePatch U T : Set U) :=
  subsetPatchHomeomorph U (S ∩ T) (fun _ hz => hS hz.1)

theorem restrictCodomainChart_transitionEquiv {U S T : Set Y} {f : E → U}
    (χ : CoverChart (Subtype.val ∘ f) S I) (ψ : CoverChart (Subtype.val ∘ f) T J)
    (hS : S ⊆ U) (hT : T ⊆ U) (x : (S ∩ T : Set Y)) :
    (restrictCodomainChart χ hS).transitionEquiv (restrictCodomainChart ψ hT)
      (overlapHomeomorph U S T hS x) = χ.transitionEquiv ψ x := by
  ext i
  rfl

theorem restrictCodomainChart_transitionRatio {U S T : Set Y} {f : E → U}
    (χ : CoverChart (Subtype.val ∘ f) S I) (ψ : CoverChart (Subtype.val ∘ f) T J)
    (hS : S ⊆ U) (hT : T ⊆ U) (x y : (S ∩ T : Set Y)) :
    (restrictCodomainChart χ hS).transitionRatio (restrictCodomainChart ψ hT)
      (overlapHomeomorph U S T hS x) (overlapHomeomorph U S T hS y) = χ.transitionRatio ψ x y := by
  rw [CoverChart.transitionRatio, restrictCodomainChart_transitionEquiv,
    restrictCodomainChart_transitionEquiv]
  rfl

/-- The actual patch path is transported by the canonical base homeomorphism,
so it is a path in the original subtype-valued covering's base patch. -/
def transportPatchPath (U S : Set Y) (hS : S ⊆ U) {x y : S} (γ : Path x y) :
    Path (subsetPatchHomeomorph U S hS x) (subsetPatchHomeomorph U S hS y) :=
  γ.map (subsetPatchHomeomorph U S hS).continuous

theorem transportPatchPath_value (U S : Set Y) (hS : S ⊆ U) {x y : S}
    (γ : Path x y) (t : unitInterval) :
    (transportPatchPath U S hS γ t).val.val = (γ t).val := rfl

end NLACodomainSubtypeCharts

end

/-! Explicit complex-scaled local power lifts and actual monodromy block charges with whole-neighborhood range guards. -/

noncomputable section

namespace NLAChartMonodromyBlocks

open Set Topology NLAPowerMapMonodromy
open scoped BigOperators

theorem exists_complex_chart_lifts (F : ℂ → ℂ) (χ : OpenPartialHomeomorph ℂ ℂ)
    (t ξ : ℂ) (n : ℕ) (hn : n ≠ 0) (V : Set ℂ) (δ : ℝ)
    (hNorm : ‖ξ‖ < δ)
    (hTarget : ∀ z : ℂ, ‖z‖ < δ → z ∈ χ.target ∧ χ.symm z ∈ V)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t) (a : PowerFiber n) :
    ∃ Γ : C(unitInterval, ℂ),
      Γ 0 = χ.symm (ξ * a.val.val) ∧
      Γ 1 = χ.symm (ξ * a.val.val * rootPhase n) ∧
      (∀ θ, Γ θ ∈ V) ∧
      ∀ θ, F (Γ θ) = t + ξ ^ n * Complex.exp (turn θ.val) := by
  let inner : C(unitInterval, ℂ) :=
    ⟨fun θ => ξ * NLALocalPowerChartLoops.rootCurve n a.val.val θ,
      continuous_const.mul (NLALocalPowerChartLoops.rootCurve_continuous n a.val.val)⟩
  have hInnerNorm : ∀ θ, ‖inner θ‖ = ‖ξ‖ := by
    intro θ
    simp only [inner, ContinuousMap.coe_mk, norm_mul,
      NLALocalPowerChartLoops.rootCurve_norm_one n hn a.val.val (powerFiber_pow n a), mul_one]
  have hIn : ∀ θ, inner θ ∈ χ.target ∧ χ.symm (inner θ) ∈ V := by
    intro θ
    apply hTarget
    rw [hInnerNorm]
    exact hNorm
  have hContinuous : Continuous (fun θ => χ.symm (inner θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (χ.continuousAt_symm (hIn θ).1).comp inner.continuous.continuousAt
  let Γ : C(unitInterval, ℂ) := ⟨fun θ => χ.symm (inner θ), hContinuous⟩
  refine ⟨Γ, ?_, ?_, (fun θ => (hIn θ).2), ?_⟩
  · simp only [Γ, ContinuousMap.coe_mk, inner, NLALocalPowerChartLoops.rootCurve_zero]
  · simp only [Γ, ContinuousMap.coe_mk, inner, NLALocalPowerChartLoops.rootCurve_one, mul_assoc]
    rfl
  · intro θ
    have hInv : χ (Γ θ) = inner θ := χ.right_inv (hIn θ).1
    have hValue : F (Γ θ) = t + (χ (Γ θ)) ^ n :=
      (sub_eq_iff_eq_add.mp (hPower _ (hIn θ).2).symm).trans (add_comm _ _)
    rw [hValue, hInv]
    change t + (ξ * NLALocalPowerChartLoops.rootCurve n a.val.val θ) ^ n = _
    rw [mul_pow, NLALocalPowerChartLoops.rootCurve_pow n hn a.val.val (powerFiber_pow n a)]
    rfl

theorem chart_monodromy_intertwines {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (y : X) (γ : Path y y) (t ξ : ℂ) (n : ℕ) (hn : n ≠ 0)
    (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ) (δ : ℝ)
    (hNorm : ‖ξ‖ < δ)
    (hTarget : ∀ z : ℂ, ‖z‖ < δ → z ∈ χ.target ∧ χ.symm z ∈ V)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t)
    (hRange : V ⊆ range embed)
    (hγ : ∀ θ, base (γ θ) = t + ξ ^ n * Complex.exp (turn θ.val))
    (L : PowerFiber n ↪ p ⁻¹' {y})
    (hL : ∀ a, embed (L a).val = χ.symm (ξ * a.val.val)) :
    ∀ a, hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ)) (L a) =
      L (powerMonodromy n hn a) := by
  intro a
  obtain ⟨Γ, hZero, hOne, hIn, hProjection⟩ :=
    exists_complex_chart_lifts F χ t ξ n hn V δ hNorm hTarget hPower a
  have hEnd := NLALocalPowerChartLoops.monodromy_endpoint_of_embedded_lift
    hp embed hEmbed base hBase F hComm y γ (L a) Γ
    (fun θ => hRange (hIn θ)) (hZero.trans (hL a).symm)
    (fun θ => (hProjection θ).trans (hγ θ).symm)
  apply Subtype.ext
  apply hEmbed.injective
  calc
    embed ((hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ))) (L a)).val = Γ 1 := hEnd
    _ = χ.symm (ξ * a.val.val * rootPhase n) := hOne
    _ = embed (L (powerMonodromy n hn a)).val := by
      rw [hL, powerMonodromy_apply]
      rw [mul_assoc]

/-- The exact charge is derived from analytic chart equations and actual lift
uniqueness. No local cycle, permutation intertwining or charge is assumed. -/
theorem chart_monodromy_cycle_charge {ι E X : Type*} [Fintype ι]
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (y : X) [Fintype (p ⁻¹' {y})] (γ : Path y y) (t : ℂ)
    (ξ : ι → ℂ) (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (χ : ι → OpenPartialHomeomorph ℂ ℂ) (V : ι → Set ℂ) (δ : ι → ℝ)
    (hNorm : ∀ i, ‖ξ i‖ < δ i)
    (hTarget : ∀ i z, ‖z‖ < δ i → z ∈ (χ i).target ∧ (χ i).symm z ∈ V i)
    (hPower : ∀ i z, z ∈ V i → (χ i z) ^ n i = F z - t)
    (hRange : ∀ i, V i ⊆ range embed)
    (hγ : ∀ i θ, base (γ θ) = t + ξ i ^ n i * Complex.exp (turn θ.val))
    (L : ∀ i, PowerFiber (n i) ↪ p ⁻¹' {y})
    (hL : ∀ i a, embed (L i a).val = (χ i).symm (ξ i * a.val.val))
    (hCover : ∀ z : p ⁻¹' {y}, ∃ i a, L i a = z)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    NLAEquivariantCycles.cycleCharge
      (hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ))) = ∑ i, (n i - 1) := by
  apply NLAActualPowerBlocks.actual_positive_power_block_charge n hn _ L _ hCover hDisj
  intro i
  exact chart_monodromy_intertwines hp embed hEmbed base hBase F hComm
    y γ t (ξ i) (n i) (hn i) (χ i) (V i) (δ i) (hNorm i)
    (hTarget i) (hPower i) (hRange i) (hγ i) (L i) (hL i)

end NLAChartMonodromyBlocks

end

/-! Actual power-chart monodromy with range membership required only over the regular base. -/

noncomputable section

namespace NLAChartMonodromyOverBase

open Set Topology NLAPowerMapMonodromy
open scoped BigOperators

theorem chart_monodromy_intertwines_over_base {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (y : X) (γ : Path y y) (t ξ : ℂ) (n : ℕ) (hn : n ≠ 0)
    (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ) (δ : ℝ)
    (hNorm : ‖ξ‖ < δ)
    (hTarget : ∀ z : ℂ, ‖z‖ < δ → z ∈ χ.target ∧ χ.symm z ∈ V)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t)
    (hRange : ∀ z ∈ V, F z ∈ range base → z ∈ range embed)
    (hγ : ∀ θ, base (γ θ) = t + ξ ^ n * Complex.exp (turn θ.val))
    (L : PowerFiber n ↪ p ⁻¹' {y})
    (hL : ∀ a, embed (L a).val = χ.symm (ξ * a.val.val)) :
    ∀ a, hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ)) (L a) =
      L (powerMonodromy n hn a) := by
  intro a
  obtain ⟨Γ, hZero, hOne, hIn, hProjection⟩ :=
    NLAChartMonodromyBlocks.exists_complex_chart_lifts F χ t ξ n hn V δ hNorm hTarget hPower a
  have hLiftRange : ∀ θ, Γ θ ∈ range embed := by
    intro θ
    apply hRange _ (hIn θ)
    exact ⟨γ θ, (hγ θ).trans (hProjection θ).symm⟩
  have hEnd := NLALocalPowerChartLoops.monodromy_endpoint_of_embedded_lift
    hp embed hEmbed base hBase F hComm y γ (L a) Γ
    hLiftRange (hZero.trans (hL a).symm)
    (fun θ => (hProjection θ).trans (hγ θ).symm)
  apply Subtype.ext
  apply hEmbed.injective
  calc
    embed ((hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ))) (L a)).val = Γ 1 := hEnd
    _ = χ.symm (ξ * a.val.val * rootPhase n) := hOne
    _ = embed (L (powerMonodromy n hn a)).val := by
      rw [hL, powerMonodromy_apply]
      rw [mul_assoc]

theorem chart_monodromy_cycle_charge_over_base {ι E X : Type*} [Fintype ι]
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (y : X) [Fintype (p ⁻¹' {y})] (γ : Path y y) (t : ℂ)
    (ξ : ι → ℂ) (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (χ : ι → OpenPartialHomeomorph ℂ ℂ) (V : ι → Set ℂ) (δ : ι → ℝ)
    (hNorm : ∀ i, ‖ξ i‖ < δ i)
    (hTarget : ∀ i z, ‖z‖ < δ i → z ∈ (χ i).target ∧ (χ i).symm z ∈ V i)
    (hPower : ∀ i z, z ∈ V i → (χ i z) ^ n i = F z - t)
    (hRange : ∀ i z, z ∈ V i → F z ∈ range base → z ∈ range embed)
    (hγ : ∀ i θ, base (γ θ) = t + ξ i ^ n i * Complex.exp (turn θ.val))
    (L : ∀ i, PowerFiber (n i) ↪ p ⁻¹' {y})
    (hL : ∀ i a, embed (L i a).val = (χ i).symm (ξ i * a.val.val))
    (hCover : ∀ z : p ⁻¹' {y}, ∃ i a, L i a = z)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    NLAEquivariantCycles.cycleCharge
      (hp.monodromyPerm y (FundamentalGroup.fromPath (.mk γ))) = ∑ i, (n i - 1) := by
  apply NLAActualPowerBlocks.actual_positive_power_block_charge n hn _ L _ hCover hDisj
  intro i
  exact chart_monodromy_intertwines_over_base hp embed hEmbed base hBase F hComm
    y γ t (ξ i) (n i) (hn i) (χ i) (V i) (δ i) (hNorm i)
    (hTarget i) (hPower i) (hRange i) (hγ i) (L i) (hL i)

end NLAChartMonodromyOverBase

end

/-! Constructed proper-map small-circle covering monodromy and exact exhaustive local ramification charge. -/

noncomputable section

namespace NLAProperCircleMonodromy

open Set Topology NLAPowerMapMonodromy
open scoped BigOperators

def puncturedBall (t : ℂ) (R : ℝ) : Set ℂ := Metric.ball t R \ {t}

theorem circle_value_mem (t b : ℂ) (R : ℝ) (hb : b ≠ 0) (hR : ‖b‖ < R)
    (θ : unitInterval) : t + b * Complex.exp (turn θ.val) ∈ puncturedBall t R := by
  have hNorm : ‖b * Complex.exp (turn θ.val)‖ = ‖b‖ := by
    simp [norm_mul, Complex.norm_exp, turn, Complex.mul_re, Complex.mul_im]
  constructor
  · simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hNorm] using hR
  · change t + b * Complex.exp (turn θ.val) ≠ t
    intro h
    have hz : b * Complex.exp (turn θ.val) = 0 :=
      add_left_cancel (by simpa using h : t + b * Complex.exp (turn θ.val) = t + 0)
    exact mul_ne_zero hb (Complex.exp_ne_zero _) hz

def circlePoint (t b : ℂ) (R : ℝ) (hb : b ≠ 0) (hR : ‖b‖ < R) : puncturedBall t R :=
  ⟨t + b, by simpa [turn] using circle_value_mem t b R hb hR 0⟩

def circleLoop (t b : ℂ) (R : ℝ) (hb : b ≠ 0) (hR : ‖b‖ < R) :
    Path (circlePoint t b R hb hR) (circlePoint t b R hb hR) where
  toFun θ := ⟨t + b * Complex.exp (turn θ.val), circle_value_mem t b R hb hR θ⟩
  continuous_toFun := by dsimp [turn]; fun_prop
  source' := by apply Subtype.ext; simp [turn, circlePoint]
  target' := by apply Subtype.ext; simp [turn, circlePoint, Complex.exp_two_pi_mul_I]

def restrictionFiberEquiv {E : Type*} (f : E → ℂ) (S : Set ℂ) (y : S) :
    f ⁻¹' {y.val} ≃ (S.restrictPreimage f) ⁻¹' {y} where
  toFun z := ⟨⟨z.val, by change f z.val ∈ S; rw [show f z.val = y.val from z.property]; exact y.property⟩,
    by apply Subtype.ext; exact z.property⟩
  invFun z := ⟨z.val.val, congrArg Subtype.val z.property⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; apply Subtype.ext; rfl

theorem restrictionFiberEquiv_val {E : Type*} (f : E → ℂ) (S : Set ℂ) (y : S)
    (z : f ⁻¹' {y.val}) : (restrictionFiberEquiv f S y z).val.val = z.val := rfl

theorem exists_equiv_of_exhaustive_embeddings {ι β : Type*} {A : ι → Type*}
    (L : ∀ i, A i ↪ β) (hCover : ∀ b, ∃ i a, L i a = b)
    (hDisj : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    Nonempty ((Σ i, A i) ≃ β) := by
  classical
  refine ⟨Equiv.ofBijective (fun x => L x.1 x.2) ⟨?_, ?_⟩⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    by_cases hij : i = j
    · subst j
      have hab : a = b := (L i).injective h
      subst b
      rfl
    · exact False.elim (Set.disjoint_left.mp (hDisj i j hij) ⟨a, rfl⟩ ⟨b, h.symm⟩)
  · intro b
    obtain ⟨i, a, h⟩ := hCover b
    exact ⟨⟨i, a⟩, h⟩

/-- Exact local ramification charge for the actual covering of a punctured
target ball. Properness derives all global sheet blocks; actual analytic chart
lifts derive their monodromy. The result also constructs a finite fiber model.
No sheet exhaustion, permutation intertwining, or cycle charge is assumed. -/
theorem exists_small_circle_charge {E : Type*} [MetricSpace E]
    (embed : E ↪ ℂ) (hEmbed : IsOpenEmbedding embed)
    (f : E → ℂ) (hf : IsProperMap f) (F : ℂ → ℂ)
    (hComm : ∀ z, f z = F (embed z))
    (t : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : IsCoveringMap ((puncturedBall t R).restrictPreimage f))
    (C : Set E) (hC : C.Finite) [Fintype C] (hFiber : f ⁻¹' {t} = C)
    (χ : E → OpenPartialHomeomorph ℂ ℂ) (n : E → ℕ) (V : E → Set ℂ)
    (hn : ∀ c ∈ C, n c ≠ 0)
    (hV : ∀ c ∈ C, IsOpen (V c)) (hCenter : ∀ c ∈ C, embed c ∈ V c)
    (hVSource : ∀ c ∈ C, V c ⊆ (χ c).source)
    (hZero : ∀ c ∈ C, χ c (embed c) = 0)
    (hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = F z - t) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ (b : ℂ) (hb : b ≠ 0), ‖b‖ < ε →
      ∀ hbR : ‖b‖ < R,
      Nonempty (((puncturedBall t R).restrictPreimage f) ⁻¹' {circlePoint t b R hb hbR} ≃
        (Σ c : C, Fin (n c.val))) ∧
      ∀ inst : Fintype (((puncturedBall t R).restrictPreimage f) ⁻¹'
          {circlePoint t b R hb hbR}),
        @NLAEquivariantCycles.cycleCharge _ inst
          (hp.monodromyPerm (circlePoint t b R hb hbR)
            (FundamentalGroup.fromPath (.mk (circleLoop t b R hb hbR)))) =
          ∑ c : C, (n c.val - 1) := by
  classical
  let U : E → Set E := fun c => embed ⁻¹' V c
  let S : E → Set E := NLAProperFiberCharts.disjointChart C U
  let P : C → Set ℂ := fun c => embed '' S c.val
  have hU : ∀ c ∈ C, IsOpen (U c) :=
    fun c hc => (hV c hc).preimage hEmbed.continuous
  have hP : ∀ c : C, IsOpen (P c) := fun c =>
    hEmbed.isOpenMap _ (NLAProperFiberCharts.disjointChart_open C hC U c.val (hU _ c.property))
  have hMem : ∀ c : C, embed c.val ∈ P c := fun c =>
    ⟨c.val, NLAProperFiberCharts.disjointChart_self_mem C U c.val (hCenter _ c.property), rfl⟩
  have hSubset : ∀ c : C, P c ⊆ V c.val := by
    intro c z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact NLAProperFiberCharts.disjointChart_subset C U c.val hx
  choose δ hδ hTarget using fun c : C => NLALocalPowerChartLoops.exists_chart_target_radius
    (χ c.val) (embed c.val) (hVSource _ c.property (hCenter _ c.property))
    (hZero _ c.property) (P c) (hP c) (hMem c)
  obtain ⟨ε₁, hε₁, hBlocks⟩ := NLAProperChartBlocks.exists_exhaustive_chart_blocks
    embed hEmbed f hf F hComm t C hC hFiber χ n V hn hV hCenter hVSource hZero hPower
  obtain ⟨ε₂, hε₂, hεBound⟩ := NLAChartFiberBlocks.exists_uniform_positive_radius
    (fun c : C => δ c ^ n c.val) (fun c => pow_pos (hδ c) _)
  refine ⟨min ε₁ (min ε₂ R), lt_min hε₁ (lt_min hε₂ hR),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro b hb hNorm hbR
  obtain ⟨ξ, hξ, L, hL, hLRange, hCover, hDisj⟩ :=
    hBlocks b hb (hNorm.trans_le (min_le_left _ _))
  have hξNorm : ∀ c, ‖ξ c‖ < δ c := by
    intro c
    by_contra hSmall
    have hLe := pow_le_pow_left₀ (hδ c).le (le_of_not_gt hSmall) (n c.val)
    have hNormPow : ‖ξ c‖ ^ n c.val = ‖b‖ := by rw [← norm_pow, (hξ c).2]
    have hbδ : ‖b‖ < δ c ^ n c.val :=
      (hNorm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_le (hεBound c)
    exact (not_le_of_gt hbδ) (hLe.trans_eq hNormPow)
  let B := puncturedBall t R
  let y : B := circlePoint t b R hb hbR
  let eR := restrictionFiberEquiv f B y
  let LR : ∀ c : C, PowerFiber (n c.val) ↪ (B.restrictPreimage f) ⁻¹' {y} :=
    fun c => (L c).trans eR.toEmbedding
  have hCoverR : ∀ z, ∃ c a, LR c a = z := by
    intro z
    obtain ⟨c, a, ha⟩ := hCover (eR.symm z)
    exact ⟨c, a, (congrArg eR ha).trans (eR.apply_symm_apply z)⟩
  have hDisjR : ∀ c d : C, c ≠ d → Disjoint (range (LR c)) (range (LR d)) := by
    intro c d hcd
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha⟩ ⟨a', ha'⟩
    have he : L c a = L d a' := eR.injective (ha.trans ha'.symm)
    exact Set.disjoint_left.mp (hDisj c d hcd) ⟨a, rfl⟩ ⟨a', he.symm⟩
  obtain ⟨eSheets⟩ := exists_equiv_of_exhaustive_embeddings LR hCoverR hDisjR
  refine ⟨⟨eSheets.symm.trans (Equiv.sigmaCongrRight
    (fun c : C => (rootFiberEquiv (n c.val) (hn _ c.property)).symm))⟩, ?_⟩
  intro inst
  letI := inst
  apply NLAChartMonodromyOverBase.chart_monodromy_cycle_charge_over_base hp
    (fun z : f ⁻¹' B => embed z.val) (hEmbed.isEmbedding.comp IsEmbedding.subtypeVal)
    Subtype.val Subtype.coe_injective F (fun z => hComm z.val)
    y (circleLoop t b R hb hbR) t ξ (fun c : C => n c.val) (fun c => hn _ c.property)
    (fun c => χ c.val) P δ hξNorm hTarget
    (fun c z hz => hPower _ c.property z (hSubset c hz)) _ _ LR _ hCoverR hDisjR
  · intro c z hz hBaseRange
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨v, hv⟩ := hBaseRange
    refine ⟨⟨x, ?_⟩, hxz⟩
    change f x ∈ B
    rw [hComm, hxz, ← hv]
    exact v.property
  · intro c θ
    change t + b * Complex.exp (turn θ.val) = _
    rw [(hξ c).2]
  · intro c a
    exact hL c a

end NLAProperCircleMonodromy

end

/-! Actual paths and chart transition ratios preserve relatively clopen local sheet blocks. -/

noncomputable section

namespace NLAClopenBlockLift

open Set Function unitInterval
open NLACoverTransition NLACoverTransition.CoverChart NLAChartLoopMonodromy

variable {E X T ι J : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace T] [TopologicalSpace ι] [TopologicalSpace J]
variable {f : E → X} {B U V : Set X} {S : Set E}

omit [TopologicalSpace X] in
theorem continuous_mem_clopen_iff [PreconnectedSpace T]
    (Γ : T → E) (hΓ : Continuous Γ) (hB : ∀ t, f (Γ t) ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) (s t : T) :
    Γ s ∈ S ↔ Γ t ∈ S := by
  let ΓB : T → (f ⁻¹' B) := fun u => ⟨Γ u, hB u⟩
  have hΓB : Continuous ΓB := hΓ.subtype_mk _
  have hc : IsClopen (Γ ⁻¹' S) := hS.preimage hΓB
  constructor
  · intro hs
    have heq := hc.eq_univ ⟨s, hs⟩
    have ht : t ∈ Γ ⁻¹' S := by rw [heq]; trivial
    exact ht
  · intro ht
    have heq := hc.eq_univ ⟨t, ht⟩
    have hs : s ∈ Γ ⁻¹' S := by rw [heq]; trivial
    exact hs

theorem liftPath_mem_clopen_iff (hf : IsCoveringMap f)
    {x y : X} (γ : Path x y) (e : E) (hstart : γ 0 = f e)
    (hB : ∀ t, γ t ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) (t : I) :
    hf.liftPath γ e hstart t ∈ S ↔ e ∈ S := by
  have h := continuous_mem_clopen_iff (f := f) (hf.liftPath γ e hstart)
    (hf.liftPath γ e hstart).continuous
    (fun u => by rw [show f (hf.liftPath γ e hstart u) = γ u from
      congrFun (hf.liftPath_lifts γ e hstart) u]; exact hB u) hS t 0
  simpa only [hf.liftPath_zero γ e hstart] using h

theorem monodromy_mem_clopen_iff (hf : IsCoveringMap f)
    {x y : X} (γ : Path x y) (e : f ⁻¹' {x}) (hB : ∀ t, γ t ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) :
    (hf.monodromy (.mk γ) e : E) ∈ S ↔ e.val ∈ S :=
  liftPath_mem_clopen_iff hf γ e.val (γ.source.trans e.property.symm) hB hS 1

theorem chart_path_mem_clopen_iff (χ : CoverChart f U ι)
    {x y : U} (γ : Path x y) (i : ι) (hB : ∀ t, (γ t).val ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) :
    χ.point i x ∈ S ↔ χ.point i y ∈ S := by
  have h := continuous_mem_clopen_iff (f := f) (fun t : I => χ.point i (γ t))
    ((χ.point_continuous i).comp γ.continuous)
    (fun t => by rw [χ.point_projects]; exact hB t) hS 0 1
  simpa only [γ.source, γ.target] using h

theorem transitionRatio_mem_clopen_iff
    (χ : CoverChart f U ι) (ψ : CoverChart f V J) (a b : (U ∩ V : Set X))
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩)
    (hγB : ∀ t, (γ t).val ∈ B) (hδB : ∀ t, (δ t).val ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) (i : ι) :
    χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S ↔
      χ.point (χ.transitionRatio ψ b a i)
        ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S := by
  have h₁ := chart_path_mem_clopen_iff χ γ i hγB hS
  have h₂ := chart_path_mem_clopen_iff ψ δ (χ.transitionEquiv ψ b i) hδB hS
  have hb := χ.transition_point ψ b i
  change ψ.point (χ.transitionEquiv ψ b i) _ = _ at hb
  have ha := χ.transition_point ψ a (χ.transitionRatio ψ b a i)
  have hi : χ.transitionEquiv ψ a (χ.transitionRatio ψ b a i) =
      χ.transitionEquiv ψ b i := by
    simp only [transitionRatio, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ψ.point (χ.transitionEquiv ψ a (χ.transitionRatio ψ b a i)) _ = _ at ha
  rw [hi] at ha
  rw [hb, ha] at h₂
  exact h₁.trans h₂

theorem transitionRatio_bijOn_clopen_block
    (χ : CoverChart f U ι) (ψ : CoverChart f V J) (a b : (U ∩ V : Set X))
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩)
    (hγB : ∀ t, (γ t).val ∈ B) (hδB : ∀ t, (δ t).val ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) :
    Set.BijOn (χ.transitionRatio ψ b a)
      {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S}
      {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S} := by
  have h := transitionRatio_mem_clopen_iff χ ψ a b γ δ hγB hδB hS
  refine ⟨fun i hi => (h i).mp hi, (χ.transitionRatio ψ b a).injective.injOn, ?_⟩
  intro j hj
  change χ.point j ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S at hj
  refine ⟨(χ.transitionRatio ψ b a).symm j, ?_, (χ.transitionRatio ψ b a).apply_symm_apply j⟩
  apply (h ((χ.transitionRatio ψ b a).symm j)).mpr
  simpa only [Equiv.apply_symm_apply] using hj

end NLAClopenBlockLift

end

/-! Constructed analytic inverse of actual proper bijections and exact rational-pencil disk branches. -/

noncomputable section

namespace NLAProperAnalyticInverse

open Set Filter Topology

/-- Extend a genuine inverse between open plane domains to a plane function.
Only its values on the target domain will be used. -/
def inverseExtension {U V : Set ℂ} (h : U ≃ₜ V) (y : ℂ) : ℂ := by
  classical
  exact if hy : y ∈ V then (h.symm ⟨y, hy⟩).val else 0

theorem inverseExtension_eq {U V : Set ℂ} (h : U ≃ₜ V) (y : ℂ) (hy : y ∈ V) :
    inverseExtension h y = (h.symm ⟨y, hy⟩).val := by
  simp [inverseExtension, hy]

theorem inverseExtension_continuousOn {U V : Set ℂ} (h : U ≃ₜ V) :
    ContinuousOn (inverseExtension h) V := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_subtype_val.comp h.symm.continuous using 1
  funext y
  exact inverseExtension_eq h y.val y.property

/-- Properness and bijectivity construct the inverse. Analyticity and a
nonzero derivative are then proved, rather than supplied for the inverse.
The nonzero derivative reuses Ray's attributed injective-holomorphic theorem. -/
theorem exists_analytic_inverse_of_proper_bijOn (F : ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F U)
    (hBij : Set.BijOn F U V)
    (hProper : IsProperMap (fun z : U => (⟨F z.val, hBij.mapsTo z.property⟩ : V))) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ V ∧ Set.InjOn φ V ∧
      (∀ y ∈ V, φ y ∈ U ∧ F (φ y) = y) ∧ ∀ z ∈ U, φ (F z) = z := by
  classical
  let f : U → V := fun z => ⟨F z.val, hBij.mapsTo z.property⟩
  have hfBij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (hBij.injOn a.property b.property (congrArg Subtype.val hab))
    · intro y
      obtain ⟨z, hz, he⟩ := hBij.surjOn y.property
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  let h : U ≃ₜ V := (Equiv.ofBijective f hfBij).toHomeomorphOfContinuousClosed
    hProper.continuous hProper.isClosedMap
  let φ := inverseExtension h
  have hRight : ∀ y ∈ V, φ y ∈ U ∧ F (φ y) = y := by
    intro y hy
    rw [show φ y = (h.symm ⟨y, hy⟩).val from inverseExtension_eq h y hy]
    exact ⟨(h.symm ⟨y, hy⟩).property, congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)⟩
  have hLeft : ∀ z ∈ U, φ (F z) = z := by
    intro z hz
    rw [show φ (F z) = (h.symm ⟨F z, hBij.mapsTo hz⟩).val from
      inverseExtension_eq h (F z) (hBij.mapsTo hz)]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨z, hz⟩)
  have hCont : ContinuousOn φ V := inverseExtension_continuousOn h
  have hAnalytic : AnalyticOnNhd ℂ φ V := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hV).mpr
    intro y hy
    have hyU := (hRight y hy).1
    have hDeriv : deriv F (φ y) ≠ 0 := Set.InjOn.deriv_ne_zero hBij.injOn hU hyU (hF _ hyU)
    have hIdentity : ∀ᶠ w in 𝓝 y, F (φ w) = w := by
      filter_upwards [hV.mem_nhds hy] with w hw
      exact (hRight w hw).2
    exact ((hF _ hyU).hasStrictDerivAt.of_local_left_inverse
      (hCont.continuousAt (hV.mem_nhds hy)) hDeriv hIdentity).hasDerivAt.differentiableAt.differentiableWithinAt
  refine ⟨φ, hAnalytic, ?_, hRight, hLeft⟩
  intro x hx y hy he
  exact ((hRight x hx).2.symm.trans (congrArg F he)).trans (hRight y hy).2

/-- Applied to the actual polynomial quotient, the constructed analytic
inverse is an actual moving-pencil root at every parameter in the disk. -/
theorem exists_rational_disk_inverse (p q : Polynomial ℂ) (U : Set ℂ) (R : ℝ)
    (hU : IsOpen U) (hPoleFree : ∀ z ∈ U, q.eval z ≠ 0)
    (hBij : Set.BijOn (NLARationalCover.rationalValue p q) U (Metric.ball (0 : ℂ) R))
    (hProper : IsProperMap (fun z : U =>
      (⟨NLARationalCover.rationalValue p q z.val, hBij.mapsTo z.property⟩ : Metric.ball (0 : ℂ) R))) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧ Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R = U ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, q.eval (φ t) ≠ 0 ∧
        (p - Polynomial.C t * q).eval (φ t) = 0) ∧
      ∀ z ∈ U, φ (NLARationalCover.rationalValue p q z) = z := by
  have hF : AnalyticOnNhd ℂ (NLARationalCover.rationalValue p q) U := by
    intro z hz
    exact (NLALocalRamification.polynomial_eval_analyticAt p z).div
      (NLALocalRamification.polynomial_eval_analyticAt q z) (hPoleFree z hz)
  obtain ⟨φ, hAnalytic, hInj, hRight, hLeft⟩ := exists_analytic_inverse_of_proper_bijOn
    (NLARationalCover.rationalValue p q) U (Metric.ball (0 : ℂ) R) hU Metric.isOpen_ball hF hBij hProper
  refine ⟨φ, hAnalytic, hInj, ?_, ?_, hLeft⟩
  · apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact (hRight t ht).1
    · intro z hz
      exact ⟨NLARationalCover.rationalValue p q z, hBij.mapsTo hz, hLeft z hz⟩
  · intro t ht
    have hq := hPoleFree (φ t) (hRight t ht).1
    refine ⟨hq, ?_⟩
    have hEq := (hRight t ht).2
    change p.eval (φ t) / q.eval (φ t) = t at hEq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    exact sub_eq_zero.mpr ((div_eq_iff hq).mp hEq)

end NLAProperAnalyticInverse

end

/-! Actual finite disk components and exact positive partition of the old regular moving fiber. -/

noncomputable section

namespace NLAFiniteDiskComponents

open Set Function Topology NLAProperRationalMap NLARationalCover NLAComponentMonodromy
open scoped BigOperators

def zeroInDisk (p q : Polynomial ℂ) (r : ℝ) (hr : 0 < r)
    (z : rationalMap p q ⁻¹' {(0 : ℂ)}) : diskPreimage p q r :=
  ⟨z.val, by
    change rationalMap p q z.val ∈ Metric.ball (0 : ℂ) r
    rw [show rationalMap p q z.val = 0 from z.property]
    simpa using hr⟩

def zeroComponent (p q : Polynomial ℂ) (r : ℝ) (hr : 0 < r) :
    (rationalMap p q ⁻¹' {(0 : ℂ)}) → ConnectedComponents (diskPreimage p q r) :=
  fun z => ConnectedComponents.mk (zeroInDisk p q r hr z)

/-- Every actual disk component contains an old moving root, since its
regular restriction surjects onto the disk's regular values. -/
theorem zeroComponent_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) :
    Surjective (zeroComponent p q r hr) := by
  intro c
  obtain ⟨z₀, rfl⟩ := ConnectedComponents.surjective_coe c
  let x₀ : diskRegularValues p q r := ⟨0, by simpa using hr, hZeroRegular⟩
  obtain ⟨z, hz⟩ := componentRegularMap_surjective p q hq hdeg hcop r z₀ x₀
  let a : rationalMap p q ⁻¹' {(0 : ℂ)} :=
    ⟨z.val.val, congrArg Subtype.val hz⟩
  refine ⟨a, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  change zeroInDisk p q r hr a ∈ connectedComponent z₀
  have he : zeroInDisk p q r hr a = diskRegularForget p q r z.val := Subtype.ext rfl
  rw [he]
  exact z.property

theorem finite_disk_components (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) :
    Finite (ConnectedComponents (diskPreimage p q r)) := by
  letI := (rationalMap_finite_fibers p q hdeg 0).to_subtype
  exact Finite.of_surjective _ (zeroComponent_surjective p q hq hdeg hcop r hr hZeroRegular)

theorem disk_component_count_le_degree (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) :
    Nat.card (ConnectedComponents (diskPreimage p q r)) ≤ p.natDegree := by
  letI := (rationalMap_finite_fibers p q hdeg 0).to_subtype
  calc
    Nat.card (ConnectedComponents (diskPreimage p q r)) ≤ Nat.card (rationalMap p q ⁻¹' {(0 : ℂ)}) :=
      Nat.card_le_card_of_surjective _ (zeroComponent_surjective p q hq hdeg hcop r hr hZeroRegular)
    _ = p.natDegree := rationalMap_regular_fiber_card p q hq hdeg hcop 0 hZeroRegular

theorem component_zero_fiber_card_pos (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q)
    (c : ConnectedComponents (diskPreimage p q r)) :
    0 < Nat.card (zeroComponent p q r hr ⁻¹' {c}) := by
  letI := (rationalMap_finite_fibers p q hdeg 0).to_subtype
  obtain ⟨z, hz⟩ := zeroComponent_surjective p q hq hdeg hcop r hr hZeroRegular c
  letI : Nonempty (zeroComponent p q r hr ⁻¹' {c}) := ⟨⟨z, hz⟩⟩
  exact Nat.card_pos

/-- Exact partition of the actual old moving fiber among all actual disk
components, including positivity for every component via the preceding lemma. -/
theorem sum_component_degrees (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) :
    letI := finite_disk_components p q hq hdeg hcop r hr hZeroRegular
    letI := Fintype.ofFinite (ConnectedComponents (diskPreimage p q r))
    ∑ c : ConnectedComponents (diskPreimage p q r),
      Nat.card (zeroComponent p q r hr ⁻¹' {c}) = p.natDegree := by
  letI := (rationalMap_finite_fibers p q hdeg 0).to_subtype
  letI := finite_disk_components p q hq hdeg hcop r hr hZeroRegular
  letI := Fintype.ofFinite (ConnectedComponents (diskPreimage p q r))
  calc
    (∑ c : ConnectedComponents (diskPreimage p q r), Nat.card (zeroComponent p q r hr ⁻¹' {c})) =
        Nat.card (Σ c : ConnectedComponents (diskPreimage p q r), zeroComponent p q r hr ⁻¹' {c}) :=
      (Nat.card_sigma).symm
    _ = Nat.card (rationalMap p q ⁻¹' {(0 : ℂ)}) := Nat.card_congr (Equiv.sigmaFiberEquiv (zeroComponent p q r hr))
    _ = p.natDegree := rationalMap_regular_fiber_card p q hq hdeg hcop 0 hZeroRegular

end NLAFiniteDiskComponents

end

/-! Actual local order bound and whole-disk degree-one component bijection with genuine disk-valued properness. -/

noncomputable section

namespace NLADegreeOneComponent

open Set Filter Topology Function Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy
  NLAPowerMapMonodromy NLAChartFiberBlocks NLALocalPowerNormalForm NLASlitCoverTrivialisation

theorem power_order_le_card {A : Type*} [Finite A] (n : ℕ) (hn : n ≠ 0)
    (L : PowerFiber n ↪ A) : n ≤ Nat.card A := by
  rw [← powerFiber_nat_card n hn]
  exact Nat.card_le_card_of_injective L L.injective

theorem covering_bijective_of_singleton_fiber {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : E → X) (hf : IsCoveringMap f) (b : X) (hCard : Nat.card (f ⁻¹' {b}) = 1) :
    Function.Bijective f := by
  classical
  obtain ⟨hSub, hNe⟩ := Nat.card_eq_one_iff_unique.mp hCard
  letI := hSub
  let a : f ⁻¹' {b} := Classical.choice hNe
  let H := coveringProductHomeomorph hf b
  constructor
  · intro x y hxy
    have hx := coveringProductHomeomorph_projects hf b (H.symm x)
    have hy := coveringProductHomeomorph_projects hf b (H.symm y)
    change f (H (H.symm x)) = (H.symm x).2 at hx
    change f (H (H.symm y)) = (H.symm y).2 at hy
    rw [H.apply_symm_apply] at hx hy
    apply H.symm.injective
    exact Prod.ext (Subsingleton.elim _ _) (hx.symm.trans (hxy.trans hy))
  · intro y
    exact ⟨H (a, y), coveringProductHomeomorph_projects hf b (a, y)⟩

def fullComponentMap (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R)
    (z : connectedComponent z₀) : Metric.ball (0 : ℂ) R :=
  ⟨rationalMap p q z.val.val, z.val.property⟩

theorem fullComponentMap_proper (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R) :
    IsProperMap (fullComponentMap p q R z₀) := by
  have hP := proper_restrictPreimage_of_finite_fibers (rationalMap_isProperMap p q hq hdeg hcop)
    (rationalMap_finite_fibers p q hdeg) (Metric.ball (0 : ℂ) R)
  exact hP.restrict isClosed_connectedComponent

def componentPlaneHomeomorph (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R) :
    connectedComponent z₀ ≃ₜ planeComponent p q R z₀ :=
  (diskPlaneInclusion_isOpenEmbedding p q R).isEmbedding.homeomorphImage (connectedComponent z₀)

theorem componentPlaneHomeomorph_value (p q : Polynomial ℂ) (R : ℝ)
    (z₀ : diskPreimage p q R) (z : connectedComponent z₀) :
    (componentPlaneHomeomorph p q R z₀ z).val = z.val.val.val := rfl

theorem planeComponent_poleFree (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R) :
    ∀ z ∈ planeComponent p q R z₀, q.eval z ≠ 0 := by
  rintro z ⟨w, hw, rfl⟩
  exact w.val.property

theorem planeComponent_mapsTo (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R) :
    Set.MapsTo (rationalValue p q) (planeComponent p q R z₀) (Metric.ball (0 : ℂ) R) := by
  rintro z ⟨w, hw, rfl⟩
  exact w.property

def planeComponentMap (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R)
    (z : planeComponent p q R z₀) : Metric.ball (0 : ℂ) R :=
  ⟨rationalValue p q z.val, planeComponent_mapsTo p q R z₀ z.property⟩

theorem planeComponentMap_comp_homeomorph (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R) :
    planeComponentMap p q R z₀ ∘ componentPlaneHomeomorph p q R z₀ = fullComponentMap p q R z₀ := rfl

theorem planeComponentMap_proper (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R) :
    IsProperMap (planeComponentMap p q R z₀) := by
  let H := componentPlaneHomeomorph p q R z₀
  have hP := (fullComponentMap_proper p q hq hdeg hcop R z₀).comp H.symm.isProperMap
  have he : fullComponentMap p q R z₀ ∘ H.symm = planeComponentMap p q R z₀ := by
    funext z
    have h := congrFun (planeComponentMap_comp_homeomorph p q R z₀) (H.symm z)
    change planeComponentMap p q R z₀ (H (H.symm z)) = fullComponentMap p q R z₀ (H.symm z) at h
    rw [H.apply_symm_apply] at h
    exact h.symm
  rw [he] at hP
  exact hP

/-- An actual local fibre parametrization embeds into an actual covering
fibre once its points are proved to belong to the embedded total space. -/
theorem exists_fiber_embedding_of_range {A E X : Type*} (embed : E ↪ ℂ) (base : X ↪ ℂ)
    (p : E → X) (F : ℂ → ℂ) (hComm : ∀ z, base (p z) = F (embed z))
    (y : X) (V : Set ℂ) (e : A ≃ {z : ℂ // z ∈ V ∧ F z = base y})
    (hRange : ∀ z ∈ V, F z = base y → z ∈ range embed) :
    ∃ L : A ↪ p ⁻¹' {y}, ∀ a, embed (L a).val = (e a).val := by
  classical
  let lift : A → E := fun a => (hRange (e a).val (e a).property.1 (e a).property.2).choose
  have hLift : ∀ a, embed (lift a) = (e a).val :=
    fun a => (hRange (e a).val (e a).property.1 (e a).property.2).choose_spec
  let l : A → p ⁻¹' {y} := fun a => ⟨lift a, base.injective (by
    rw [hComm, hLift]
    exact (e a).property.2)⟩
  have hInj : Function.Injective l := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    exact (hLift a).symm.trans ((congrArg embed (congrArg Subtype.val hab)).trans (hLift b))
  exact ⟨⟨l, hInj⟩, hLift⟩

/-- A local power chart inside the actual component cannot have more sheets
than an actual regular component fibre. No C-valued properness of the disk
component is assumed or used. -/
theorem component_chart_order_le_degree (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (w : ℂ) (hw : w ∈ planeComponent p q R z₀)
    (n : ℕ) (hn : n ≠ 0) (χ : OpenPartialHomeomorph ℂ ℂ)
    (V : Set ℂ) (hV : IsOpen V) (hwV : w ∈ V)
    (hVComp : V ⊆ planeComponent p q R z₀) (hVSource : V ⊆ χ.source)
    (hχw : χ w = 0)
    (hPower : ∀ z ∈ V, χ z ^ n = rationalValue p q z - rationalValue p q w) :
    n ≤ Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) := by
  classical
  let F := rationalValue p q
  let t := F w
  obtain ⟨δ, hδ, hEquiv⟩ := exists_small_chart_fiber_equivs F χ w t n hn (hVSource hwV)
    hχw V hV hwV hVSource hPower
  obtain ⟨ε, hε, hRoots⟩ := exists_uniform_small_roots (fun _ : Unit => n) (fun _ => hn)
    (fun _ => δ) (fun _ => hδ)
  let bad : Set ℂ := insert t (criticalValues p q)
  have hBad : bad.Finite := (criticalValues_finite p q).insert t
  have hOpen : IsOpen (Metric.ball t ε ∩ Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.inter Metric.isOpen_ball
  have htBall : t ∈ Metric.ball (0 : ℂ) R := planeComponent_mapsTo p q R z₀ hw
  have hNe : (Metric.ball t ε ∩ Metric.ball (0 : ℂ) R).Nonempty :=
    ⟨t, by simpa only [Metric.mem_ball, dist_self] using hε, htBall⟩
  obtain ⟨y, hy, hyAvoid⟩ := hBad.countable.dense_compl ℂ |>.inter_open_nonempty
    (Metric.ball t ε ∩ Metric.ball (0 : ℂ) R) hOpen hNe
  have hyNe : y ≠ t := by
    intro he
    apply hyAvoid
    rw [he]
    exact Set.mem_insert t _
  have hyReg : y ∈ regularValues p q := fun h => hyAvoid (Set.mem_insert_of_mem t h)
  have hSmall : ‖y - t‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hy.1
  obtain ⟨ξ, hξ⟩ := hRoots (y - t) (sub_ne_zero.mpr hyNe) hSmall
  obtain ⟨e, he⟩ := hEquiv (ξ ()) (hξ ()).1 (hξ ()).2.2
  have hBase : t + ξ () ^ n = y := by rw [(hξ ()).2.1]; ring
  clear he
  rw [hBase] at e
  let y₀ : diskRegularValues p q R := ⟨y, hy.2, hyReg⟩
  let embed : componentRegularSet p q R z₀ ↪ ℂ :=
    ⟨componentPlaneInclusion p q R z₀, (componentPlaneInclusion_isEmbedding p q R z₀).injective⟩
  let base : diskRegularValues p q R ↪ ℂ := ⟨Subtype.val, Subtype.coe_injective⟩
  obtain ⟨L, hL⟩ := exists_fiber_embedding_of_range embed base (componentRegularMap p q R z₀) F
    (fun _ => rfl) y₀ V e (by
      intro z hz hzy
      change z ∈ range (componentPlaneInclusion p q R z₀)
      rw [componentPlaneInclusion_range p q R z₀]
      refine ⟨hVComp hz, ?_⟩
      intro hCrit
      apply hyReg
      change F z = y at hzy
      rw [← hzy]
      exact hCrit.2)
  letI := (componentRegularMap_finite_fibers p q hdeg R z₀ y₀).to_subtype
  calc
    n ≤ Nat.card (componentRegularMap p q R z₀ ⁻¹' {y₀}) := power_order_le_card n hn L
    _ = Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) :=
      componentRegularMap_fiber_card_constant p q hq hdeg hcop R z₀ y₀ b₀
theorem planeComponent_deriv_ne_zero_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    ∀ w ∈ planeComponent p q R z₀, deriv (rationalValue p q) w ≠ 0 := by
  intro w hw
  let t := rationalValue p q w
  have hqw := planeComponent_poleFree p q R z₀ w hw
  have hP : p - Polynomial.C t * q ≠ 0 := fiberPolynomial_ne_zero p q hdeg t
  have hRoot : (p - Polynomial.C t * q).eval w = 0 :=
    (rationalMap_eq_iff_fiber_root p q t ⟨w, hqw⟩).mp rfl
  obtain ⟨hn, χ, V, hV, hwV, hVSource, hVPole, hχw, hAnalytic, hD, hPower⟩ :=
    polynomial_quotient_local_power_normal_form p q t w hP hRoot hqw
  have hn0 : (p - Polynomial.C t * q).rootMultiplicity w ≠ 0 := by omega
  have hLe := component_chart_order_le_degree p q hq hdeg hcop R z₀ b₀ w hw _ hn0 χ
    (V ∩ planeComponent p q R z₀) (hV.inter (planeComponent_open p q R z₀)) ⟨hwV, hw⟩
    inter_subset_right (fun z hz => hVSource hz.1) hχw (fun z hz => hPower z hz.1)
  rw [hOne] at hLe
  have hn1 : (p - Polynomial.C t * q).rootMultiplicity w = 1 := by omega
  have hEq : rationalValue p q =ᶠ[𝓝 w] (fun z => χ z + t) := by
    filter_upwards [hV.mem_nhds hwV] with z hz
    have h := hPower z hz
    rw [hn1, pow_one] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hF : HasDerivAt (rationalValue p q) (deriv χ w) w :=
    ((hAnalytic w hwV).hasStrictDerivAt.hasDerivAt.add_const t).congr_of_eventuallyEq hEq
  rw [hF.deriv]
  exact hD

theorem planeComponent_no_criticalPoints_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    ∀ w ∈ planeComponent p q R z₀, w ∉ criticalPoints p q := by
  intro w hw hCrit
  have hD := rationalValue_hasStrictDerivAt p q w (planeComponent_poleFree p q R z₀ w hw)
  apply planeComponent_deriv_ne_zero_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne w hw
  have hEval : (criticalPolynomial p q).eval w = 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using Polynomial.aeval_eq_zero_of_mem_rootSet hCrit.1
  rw [hD.hasDerivAt.deriv, hEval, zero_div]

theorem planeComponent_localHomeomorphOn_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    IsLocalHomeomorphOn (rationalValue p q) (planeComponent p q R z₀) := by
  intro w hw
  have hD := rationalValue_hasStrictDerivAt p q w (planeComponent_poleFree p q R z₀ w hw)
  have hne : (criticalPolynomial p q).eval w / (q.eval w) ^ 2 ≠ 0 := by
    rw [← hD.hasDerivAt.deriv]
    exact planeComponent_deriv_ne_zero_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne w hw
  exact ⟨_, (hD.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source, by simp⟩

theorem planeComponentMap_localHomeomorph_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    IsLocalHomeomorph (planeComponentMap p q R z₀) := by
  have hIncl := (planeComponent_open p q R z₀).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hOn := (planeComponent_localHomeomorphOn_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne).comp
    (hIncl.isLocalHomeomorphOn (s := univ)) (fun z _ => z.property)
  have hWhole : IsLocalHomeomorph (fun z : planeComponent p q R z₀ => rationalValue p q z.val) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hOn
  exact hWhole.of_comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (planeComponentMap_proper p q hq hdeg hcop R z₀).continuous

theorem planeComponentMap_finite_fibers (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (R : ℝ) (z₀ : diskPreimage p q R) (y : Metric.ball (0 : ℂ) R) :
    (planeComponentMap p q R z₀ ⁻¹' {y}).Finite := by
  let e : planeComponent p q R z₀ → PoleFreeDomain q :=
    fun z => ⟨z.val, planeComponent_poleFree p q R z₀ z.val z.property⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : PoleFreeDomain q => z.val) hab
  have hFin := Set.Finite.preimage (f := e) he.injOn (rationalMap_finite_fibers p q hdeg y.val)
  apply hFin.subset
  intro z hz
  exact congrArg Subtype.val hz

theorem planeComponentMap_covering_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    IsCoveringMap (planeComponentMap p q R z₀) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (planeComponentMap_proper p q hq hdeg hcop R z₀).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => planeComponentMap_finite_fibers p q hdeg R z₀ y)
    (planeComponentMap_localHomeomorph_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne).isLocalHomeomorphOn
theorem fiber_equiv_of_range {E Z X Y : Type*} (embed : E ↪ Z) (base : X ↪ Y)
    (f : E → X) (g : Z → Y) (hComm : ∀ z, g (embed z) = base (f z))
    (y : X) (hRange : ∀ z, g z = base y → z ∈ range embed) :
    Nonempty ((f ⁻¹' {y}) ≃ (g ⁻¹' {base y})) := by
  classical
  let m : (f ⁻¹' {y}) → (g ⁻¹' {base y}) :=
    fun z => ⟨embed z.val, by
      change g (embed z.val) = base y
      rw [hComm, z.property]⟩
  have hm : Function.Injective m := by
    intro a b hab
    exact Subtype.ext (embed.injective (congrArg (fun z : g ⁻¹' {base y} => z.val) hab))
  have hs : Function.Surjective m := by
    intro z
    obtain ⟨a, ha⟩ := hRange z.val z.property
    have hfa : f a = y := base.injective (by rw [← hComm a, ha]; exact z.property)
    exact ⟨⟨a, hfa⟩, Subtype.ext ha⟩
  exact ⟨Equiv.ofBijective m ⟨hm, hs⟩⟩

def regularPlaneEmbedding (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R) :
    componentRegularSet p q R z₀ ↪ planeComponent p q R z₀ where
  toFun z := ⟨componentPlaneInclusion p q R z₀ z,
    ⟨diskRegularForget p q R z.val, z.property, rfl⟩⟩
  inj' a b hab := (componentPlaneInclusion_isEmbedding p q R z₀).injective
    (congrArg (fun z : planeComponent p q R z₀ => z.val) hab)

def regularBaseEmbedding (p q : Polynomial ℂ) (R : ℝ) :
    diskRegularValues p q R ↪ Metric.ball (0 : ℂ) R where
  toFun y := ⟨y.val, y.property.1⟩
  inj' a b hab := Subtype.ext (congrArg (fun z : Metric.ball (0 : ℂ) R => z.val) hab)

theorem regularPlaneEmbedding_commutes (p q : Polynomial ℂ) (R : ℝ) (z₀ : diskPreimage p q R)
    (z : componentRegularSet p q R z₀) :
    planeComponentMap p q R z₀ (regularPlaneEmbedding p q R z₀ z) =
      regularBaseEmbedding p q R (componentRegularMap p q R z₀ z) := rfl

theorem component_regular_plane_fiber_card (p q : Polynomial ℂ) (R : ℝ)
    (z₀ : diskPreimage p q R) (b₀ : diskRegularValues p q R) :
    Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) =
      Nat.card (planeComponentMap p q R z₀ ⁻¹' {regularBaseEmbedding p q R b₀}) := by
  classical
  obtain ⟨e⟩ := fiber_equiv_of_range (regularPlaneEmbedding p q R z₀) (regularBaseEmbedding p q R)
    (componentRegularMap p q R z₀) (planeComponentMap p q R z₀)
    (regularPlaneEmbedding_commutes p q R z₀) b₀ (by
      intro z hz
      have hzVal : rationalValue p q z.val = b₀.val := congrArg Subtype.val hz
      have hzRange : z.val ∈ range (componentPlaneInclusion p q R z₀) := by
        rw [componentPlaneInclusion_range p q R z₀]
        refine ⟨z.property, ?_⟩
        intro hCrit
        apply b₀.property.2
        rw [← hzVal]
        exact hCrit.2
      obtain ⟨a, ha⟩ := hzRange
      exact ⟨a, Subtype.ext ha⟩)
  exact Nat.card_congr e

/-- Degree one at an actual regular component fibre forces a genuine
bijection from the whole actual plane component onto the whole disk. -/
theorem planeComponent_bijOn_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    Set.BijOn (rationalValue p q) (planeComponent p q R z₀) (Metric.ball (0 : ℂ) R) := by
  classical
  have hr : 0 < R := by
    have hNorm : ‖rationalMap p q z₀.val‖ < R := by
      simpa only [diskPreimage, mem_preimage, Metric.mem_ball, dist_zero_right] using z₀.property
    exact (norm_nonneg _).trans_lt hNorm
  letI : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ : ℂ => Metric.nhds_basis_ball) (fun _ _ h => Metric.isPathConnected_ball h)
  letI : LocallyPathConnectedSpace (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.locallyPathConnectedSpace
  letI : ContractibleSpace (Metric.ball (0 : ℂ) R) :=
    (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, by simpa only [Metric.mem_ball, dist_self] using hr⟩
  have hPlaneOne : Nat.card (planeComponentMap p q R z₀ ⁻¹' {regularBaseEmbedding p q R b₀}) = 1 :=
    (component_regular_plane_fiber_card p q R z₀ b₀).symm.trans hOne
  have hBij := covering_bijective_of_singleton_fiber (planeComponentMap p q R z₀)
    (planeComponentMap_covering_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne)
    (regularBaseEmbedding p q R b₀) hPlaneOne
  refine ⟨planeComponent_mapsTo p q R z₀, ?_, ?_⟩
  · intro a ha b hb he
    exact congrArg Subtype.val (hBij.1 (show planeComponentMap p q R z₀ ⟨a, ha⟩ =
      planeComponentMap p q R z₀ ⟨b, hb⟩ from Subtype.ext he))
  · intro y hy
    obtain ⟨z, hz⟩ := hBij.2 ⟨y, hy⟩
    exact ⟨z.val, z.property, congrArg Subtype.val hz⟩

/-- Source-facing data consumed by the constructed analytic-inverse theorem:
actual BijOn and genuine properness into the disk, with no inverse witness. -/
theorem planeComponent_bijOn_proper_of_degree_one (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    ∃ hBij : Set.BijOn (rationalValue p q) (planeComponent p q R z₀) (Metric.ball (0 : ℂ) R),
      IsProperMap (fun z : planeComponent p q R z₀ =>
        (⟨rationalValue p q z.val, hBij.mapsTo z.property⟩ : Metric.ball (0 : ℂ) R)) := by
  refine ⟨planeComponent_bijOn_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne, ?_⟩
  exact planeComponentMap_proper p q hq hdeg hcop R z₀

end NLADegreeOneComponent

end

/-! Actual polynomial-pair specialization constructs local power charts and exact rational circle charge. -/

noncomputable section

namespace NLARationalCircleMonodromy

open Set Topology Polynomial NLAProperRationalMap NLARationalCover NLAProperCircleMonodromy
open scoped BigOperators Classical

def fiberMultiplicityCharge (p q : Polynomial ℂ) (t : ℂ) : ℕ :=
  ∑ w ∈ (fiberPolynomial p q t).roots.toFinset,
    ((fiberPolynomial p q t).rootMultiplicity w - 1)

theorem exists_punctured_ball_covering (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (t : ℂ) :
    ∃ R : ℝ, 0 < R ∧
      IsCoveringMap ((puncturedBall t R).restrictPreimage (rationalMap p q)) := by
  have hFinite : (criticalValues p q \ {t}).Finite := (criticalValues_finite p q).sdiff
  have ht : t ∈ (criticalValues p q \ {t})ᶜ := by simp
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp (hFinite.isClosed.isOpen_compl.mem_nhds ht)
  refine ⟨R, hR, ?_⟩
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply (rationalMap_coveringOn_regularValues p q hq hdeg hcop).mono
  intro z hz
  intro hCritical
  exact hBall hz.1 ⟨hCritical, hz.2⟩

theorem actual_fiber_local_power_charts (p q : Polynomial ℂ)
    (hdeg : q.degree < p.degree) (t : ℂ)
    (z : rationalMap p q ⁻¹' {t}) :
    1 ≤ (fiberPolynomial p q t).rootMultiplicity z.val.val ∧
    ∃ (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ),
      IsOpen V ∧ z.val.val ∈ V ∧ V ⊆ χ.source ∧ (∀ w ∈ V, q.eval w ≠ 0) ∧
      χ z.val.val = 0 ∧ AnalyticOnNhd ℂ χ V ∧ deriv χ z.val.val ≠ 0 ∧
      ∀ w ∈ V, (χ w) ^ ((fiberPolynomial p q t).rootMultiplicity z.val.val) =
        rationalValue p q w - t := by
  apply NLALocalPowerNormalForm.polynomial_quotient_local_power_normal_form
    p q t z.val.val (fiberPolynomial_ne_zero p q hdeg t)
  · exact (rationalMap_eq_iff_fiber_root p q t z.val).mp z.property
  · exact z.val.property

theorem fiber_sum_eq_polynomial_charge (p q : Polynomial ℂ)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (t : ℂ)
    [Fintype (rationalMap p q ⁻¹' {t})] :
    (∑ z : rationalMap p q ⁻¹' {t},
      ((fiberPolynomial p q t).rootMultiplicity z.val.val - 1)) =
      fiberMultiplicityCharge p q t := by
  classical
  let P := fiberPolynomial p q t
  have hP : P ≠ 0 := fiberPolynomial_ne_zero p q hdeg t
  apply Finset.sum_bij (fun z _ => z.val.val)
  · intro z hz
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    exact (rationalMap_eq_iff_fiber_root p q t z.val).mp z.property
  · intro z hz z' hz' h
    exact Subtype.ext (Subtype.ext h)
  · intro w hw
    have hRoot : P.IsRoot w := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hw)
    let z : PoleFreeDomain q := ⟨w, fiber_root_no_pole p q hcop t w hRoot⟩
    have hz : z ∈ rationalMap p q ⁻¹' {t} :=
      (rationalMap_eq_iff_fiber_root p q t z).mpr hRoot
    exact ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩
  · intro z hz
    rfl

/-- All topology and local orders are instantiated from the actual coprime
proper rational polynomial pair. The finite center fiber, its charts and the
punctured-ball covering are derived, not application witnesses. -/
theorem actual_rational_small_circle_charge (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (t : ℂ) :
    ∃ (R : ℝ) (hR : 0 < R)
      (hp : IsCoveringMap ((puncturedBall t R).restrictPreimage (rationalMap p q))),
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ (b : ℂ) (hb : b ≠ 0), ‖b‖ < ε →
        ∀ hbR : ‖b‖ < R,
        Nonempty ((((puncturedBall t R).restrictPreimage (rationalMap p q)) ⁻¹'
          {circlePoint t b R hb hbR}) ≃
          (Σ z : rationalMap p q ⁻¹' {t},
            Fin ((fiberPolynomial p q t).rootMultiplicity z.val.val))) ∧
        ∀ inst : Fintype (((puncturedBall t R).restrictPreimage (rationalMap p q)) ⁻¹'
            {circlePoint t b R hb hbR}),
          @NLAEquivariantCycles.cycleCharge _ inst
            (hp.monodromyPerm (circlePoint t b R hb hbR)
              (FundamentalGroup.fromPath (.mk (circleLoop t b R hb hbR)))) =
            fiberMultiplicityCharge p q t := by
  classical
  obtain ⟨R, hR, hp⟩ := exists_punctured_ball_covering p q hq hdeg hcop t
  let C : Set (PoleFreeDomain q) := rationalMap p q ⁻¹' {t}
  have hC : C.Finite := rationalMap_finite_fibers p q hdeg t
  letI : Fintype C := hC.fintype
  let n : PoleFreeDomain q → ℕ := fun z => (fiberPolynomial p q t).rootMultiplicity z.val
  choose χ V hOpen hMem hSource hPole hZero hAnalytic hDerivative hPower using
    fun z : C => (actual_fiber_local_power_charts p q hdeg t z).2
  let χE : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ := fun z =>
    if hz : z ∈ C then χ ⟨z, hz⟩ else OpenPartialHomeomorph.refl ℂ
  let VE : PoleFreeDomain q → Set ℂ := fun z => if hz : z ∈ C then V ⟨z, hz⟩ else univ
  let embed : PoleFreeDomain q ↪ ℂ := ⟨Subtype.val, Subtype.coe_injective⟩
  have hEmbed : IsOpenEmbedding embed := (poleFreeDomain_open q).isOpenEmbedding_subtypeVal
  have hn : ∀ z ∈ C, n z ≠ 0 := by
    intro z hz
    exact Nat.one_le_iff_ne_zero.mp (actual_fiber_local_power_charts p q hdeg t ⟨z, hz⟩).1
  have hVE : ∀ z ∈ C, IsOpen (VE z) := by
    intro z hz
    simpa only [VE, dif_pos hz] using hOpen ⟨z, hz⟩
  have hCenterE : ∀ z ∈ C, embed z ∈ VE z := by
    intro z hz
    change z.val ∈ VE z
    simpa only [VE, dif_pos hz] using hMem ⟨z, hz⟩
  have hSourceE : ∀ z ∈ C, VE z ⊆ (χE z).source := by
    intro z hz
    simpa only [VE, χE, dif_pos hz] using hSource ⟨z, hz⟩
  have hZeroE : ∀ z ∈ C, χE z (embed z) = 0 := by
    intro z hz
    change χE z z.val = 0
    simpa only [χE, dif_pos hz] using hZero ⟨z, hz⟩
  have hPowerE : ∀ z ∈ C, ∀ w ∈ VE z, (χE z w) ^ n z = rationalValue p q w - t := by
    intro z hz w hw
    have hwV : w ∈ V ⟨z, hz⟩ := by simpa only [VE, dif_pos hz] using hw
    simpa only [χE, dif_pos hz] using hPower ⟨z, hz⟩ w hwV
  obtain ⟨ε, hε, hεR, hCharge⟩ := exists_small_circle_charge embed hEmbed
    (rationalMap p q) (rationalMap_isProperMap p q hq hdeg hcop)
    (rationalValue p q) (fun _ => rfl) t R hR hp C hC rfl χE n VE
    hn hVE hCenterE hSourceE hZeroE hPowerE
  refine ⟨R, hR, hp, ε, hε, hεR, ?_⟩
  intro b hb hbε hbR
  obtain ⟨e, he⟩ := hCharge b hb hbε hbR
  refine ⟨e, fun inst => ?_⟩
  exact (he inst).trans (fiber_sum_eq_polynomial_charge p q hdeg hcop t)

end NLARationalCircleMonodromy

end

/-! Actual connected clopen sheet blocks derive single-cycle transition actions without orientation assumptions. -/

noncomputable section

namespace NLAConnectedChartBlock

open Set Function
open NLACoverTransition NLACoverTransition.CoverChart
open NLACoverChartGluing NLAClopenOrbitGluing NLAClopenBlockLift

variable {E X A J : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace J] [DiscreteTopology J]
variable {f : E → X} {U V B : Set X} {S : Set E}

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem constant_transitionGroup_eq_zpowers (g : Equiv.Perm A) :
    transitionGroup (fun _ : Unit => g) = Subgroup.zpowers g := by
  change Subgroup.closure (range (fun _ : Unit => g)) = Subgroup.zpowers g
  rw [show range (fun _ : Unit => g) = {g} by ext h; simp]
  exact (Subgroup.zpowers_eq_closure g).symm

/-- Actual labels at any two lower-fiber points of the connected block are
in the same orbit of the subgroup generated by the actual single ratio. The
ambient chart may contain labels belonging to other local blocks. -/
theorem connected_block_transitionGroup_orbit [PreconnectedSpace S]
    (hf : Continuous f) (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X))
    (hU : IsOpen U) (hV : IsOpen V)
    (hCover : ∀ z : S, f z.val ∈ U ∨ f z.val ∈ V)
    (hTransition : ∀ z : S, ∀ hzU : f z.val ∈ U, ∀ hzV : f z.val ∈ V,
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ b)
    (i j : A)
    (hi : χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S)
    (hj : χ.point j ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S) :
    ∃ h : transitionGroup (fun _ : Unit => χ.transitionRatio ψ b a), h • i = j := by
  let F : S → X := fun z => f z.val
  let base : S → A := fun z => extendedLabel χ i z.val
  let side : Unit → S → J := fun _ z => extendedLabel ψ (χ.transitionEquiv ψ a i) z.val
  let x : S := ⟨χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩, hi⟩
  let y : S := ⟨χ.point j ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩, hj⟩
  have hBase : ContinuousOn base (F ⁻¹' U) :=
    (extendedLabel_continuousOn χ i).comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hSide : ∀ k : Unit, ContinuousOn (side k) (F ⁻¹' V) := fun _ =>
    (extendedLabel_continuousOn ψ (χ.transitionEquiv ψ a i)).comp
      continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hx : x ∈ F ⁻¹' U := by
    change f (χ.point i _) ∈ U
    rw [χ.point_projects]
    exact ((mem_inter_iff a.val U V).mp a.property).1
  have hy : y ∈ F ⁻¹' U := by
    change f (χ.point j _) ∈ U
    rw [χ.point_projects]
    exact ((mem_inter_iff a.val U V).mp a.property).1
  have hC : ∀ z : S, z ∈ F ⁻¹' U ∨ ∃ _ : Unit, z ∈ F ⁻¹' V := by
    intro z
    rcases hCover z with hu | hv
    · exact Or.inl hu
    · exact Or.inr ⟨(), hv⟩
  have hDis : ∀ k l : Unit, k ≠ l → Disjoint (F ⁻¹' V) (F ⁻¹' V) := by
    intro k l hkl
    exact False.elim (hkl (Subsingleton.elim k l))
  have hT : ∀ (_ : Unit) (z : S), z ∈ F ⁻¹' U → z ∈ F ⁻¹' V →
      side () z = χ.transitionEquiv ψ a (base z) ∨
      side () z = χ.transitionEquiv ψ b (base z) := by
    intro k z hzU hzV
    have he := extendedLabel_transition χ ψ i (χ.transitionEquiv ψ a i) z.val hzU hzV
    rcases hTransition z hzU hzV with hLower | hUpper
    · exact Or.inl (he.trans (congrArg (fun e : A ≃ J => e (base z)) hLower))
    · exact Or.inr (he.trans (congrArg (fun e : A ≃ J => e (base z)) hUpper))
  obtain ⟨h, hh⟩ := two_chart_baseLabels_same_orbit
    (F ⁻¹' U) (fun _ : Unit => F ⁻¹' V) base side
    (fun _ : Unit => χ.transitionEquiv ψ a) (fun _ : Unit => χ.transitionEquiv ψ b)
    hC (hU.preimage (hf.comp continuous_subtype_val))
    (fun _ => hV.preimage (hf.comp continuous_subtype_val)) hBase hSide hDis hT x y hx hy
  refine ⟨h, ?_⟩
  change h.val (base x) = base y at hh
  change h.val i = j
  simpa only [base, x, y, extendedLabel_point] using hh

theorem connected_block_transitionRatio_zpow [PreconnectedSpace S]
    (hf : Continuous f) (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X)) (hU : IsOpen U) (hV : IsOpen V)
    (hCover : ∀ z : S, f z.val ∈ U ∨ f z.val ∈ V)
    (hTransition : ∀ z : S, ∀ hzU : f z.val ∈ U, ∀ hzV : f z.val ∈ V,
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ b)
    (i j : A)
    (hi : χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S)
    (hj : χ.point j ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S) :
    ∃ k : ℤ, ((χ.transitionRatio ψ b a) ^ k) i = j := by
  obtain ⟨h, hh⟩ := connected_block_transitionGroup_orbit hf χ ψ a b hU hV hCover hTransition i j hi hj
  have hmem : h.val ∈ Subgroup.zpowers (χ.transitionRatio ψ b a) := by
    rw [← constant_transitionGroup_eq_zpowers]
    exact h.property
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  exact ⟨k, by rw [hk]; exact hh⟩

/-- The actual ambient transition permutation is a cycle on the actual
lower-fiber labels of the connected clopen local block. The two paths remain
inside the small base patch; this supplies block invariance rather than an
assumed action of the ratio on the block. -/
theorem transitionRatio_isCycleOn_connected_clopen_block [PreconnectedSpace S]
    (hf : Continuous f) (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X)) (hU : IsOpen U) (hV : IsOpen V)
    (hCover : ∀ z : S, f z.val ∈ U ∨ f z.val ∈ V)
    (hTransition : ∀ z : S, ∀ hzU : f z.val ∈ U, ∀ hzV : f z.val ∈ V,
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ b)
    (γ : Path (⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ : U)
      ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩)
    (δ : Path (⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩ : V)
      ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩)
    (hγB : ∀ t, (γ t).val ∈ B) (hδB : ∀ t, (δ t).val ∈ B)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) :
    (χ.transitionRatio ψ b a).IsCycleOn
      {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S} := by
  refine ⟨transitionRatio_bijOn_clopen_block χ ψ a b γ δ hγB hδB hS, ?_⟩
  intro i hi j hj
  exact connected_block_transitionRatio_zpow hf χ ψ a b hU hV hCover hTransition i j hi hj

end NLAConnectedChartBlock

end

/-! Actual connected restricted chart patches construct paths and derive local transition cycles. -/

noncomputable section

namespace NLAConnectedPatchCycle

open Set Function
open NLACoverTransition NLACoverTransition.CoverChart NLAConnectedChartBlock

variable {E X A J : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace J] [DiscreteTopology J]
variable {f : E → X} {U V B : Set X} {S : Set E}

theorem exists_path_in_base_patch (U B : Set X) (hUB : IsPathConnected (U ∩ B))
    (x y : U) (hxB : x.val ∈ B) (hyB : y.val ∈ B) :
    ∃ γ : Path x y, ∀ t, (γ t).val ∈ B := by
  let : PathConnectedSpace (U ∩ B : Set X) := isPathConnected_iff_pathConnectedSpace.mp hUB
  let α := PathConnectedSpace.somePath
    (⟨x.val, x.property, hxB⟩ : (U ∩ B : Set X))
    (⟨y.val, y.property, hyB⟩ : (U ∩ B : Set X))
  let j : (U ∩ B : Set X) → U := fun z => ⟨z.val, z.property.1⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact ⟨α.map hj, fun t => (α t).property.2⟩

/-- The path hypotheses of the transition-cycle theorem are constructed from
actual path connectedness of the two restricted chart patches. -/
theorem transitionRatio_isCycleOn_of_connected_patches [PreconnectedSpace S]
    (hf : Continuous f) (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X)) (haB : a.val ∈ B) (hbB : b.val ∈ B)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUB : IsPathConnected (U ∩ B)) (hVB : IsPathConnected (V ∩ B))
    (hCover : ∀ z : S, f z.val ∈ U ∨ f z.val ∈ V)
    (hTransition : ∀ z : S, ∀ hzU : f z.val ∈ U, ∀ hzV : f z.val ∈ V,
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ b)
    (hS : IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S)) :
    (χ.transitionRatio ψ b a).IsCycleOn
      {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S} := by
  obtain ⟨γ, hγ⟩ := exists_path_in_base_patch U B hUB
    ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩
    ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩ haB hbB
  obtain ⟨δ, hδ⟩ := exists_path_in_base_patch V B hVB
    ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩
    ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩ hbB haB
  exact transitionRatio_isCycleOn_connected_clopen_block
    hf χ ψ a b hU hV hCover hTransition γ δ hγ hδ hS

end NLAConnectedPatchCycle

end

/-! Derived actual restricted block permutations give exact transition cycle charge. -/

noncomputable section

namespace NLAChartBlockCharge

open Set Equiv
open NLAEquivariantCycles NLACoverTransition NLACoverTransition.CoverChart
open NLAConnectedPatchCycle
open scoped BigOperators

theorem cycleCharge_partition_of_isCycleOn {ι A : Type*} [Fintype ι] [Fintype A]
    (g : Perm A) (K : ι → Set A) (hOn : ∀ c, g.IsCycleOn (K c))
    (hCover : ∀ a, ∃ c, a ∈ K c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (K c) (K d)) :
    cycleCharge g = ∑ c, (Nat.card (K c) - 1) := by
  classical
  let σ : ∀ c, Perm (K c) := fun c => g.subtypePerm (fun _ => (hOn c).apply_mem_iff)
  let L : ∀ c, (K c) ↪ A := fun _ => ⟨Subtype.val, Subtype.val_injective⟩
  have hc := cycleCharge_exhaustive_blocks σ g L (fun c => (hOn c).subtypePerm)
    (fun _ _ => rfl)
    (fun a => by obtain ⟨c, hc⟩ := hCover a; exact ⟨c, ⟨a, hc⟩, rfl⟩)
    (fun c d hcd => by
      apply Set.disjoint_left.mpr
      rintro a ⟨x, rfl⟩ ⟨y, hy⟩
      change y.val = x.val at hy
      exact (Set.disjoint_left.mp (hDisjoint c d hcd)) x.property (hy ▸ y.property))
  simpa only [Nat.card_eq_fintype_card] using hc

/-- The actual transition charge is derived from the connected/clopen sheet
blocks and concrete chart geometry. No local permutations, intertwining
equations, global cycle decomposition, or charge equality are input. -/
theorem transitionRatio_charge_of_connected_clopen_blocks
    {E X A J ι : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [Fintype A]
    [TopologicalSpace J] [DiscreteTopology J] [Fintype ι]
    {f : E → X} {U V B : Set X} (S : ι → Set E)
    [∀ c, PreconnectedSpace (S c)]
    (hf : Continuous f) (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X)) (haB : a.val ∈ B) (hbB : b.val ∈ B)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUB : IsPathConnected (U ∩ B)) (hVB : IsPathConnected (V ∩ B))
    (hCover : ∀ c, ∀ z : S c, f z.val ∈ U ∨ f z.val ∈ V)
    (hTransition : ∀ c, ∀ z : S c, ∀ hzU : f z.val ∈ U, ∀ hzV : f z.val ∈ V,
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨f z.val, hzU, hzV⟩ = χ.transitionEquiv ψ b)
    (hClopen : ∀ c, IsClopen ((Subtype.val : (f ⁻¹' B) → E) ⁻¹' S c))
    (hExhaust : ∀ z : E, f z = a.val → ∃ c, z ∈ S c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (S c) (S d)) :
    cycleCharge (χ.transitionRatio ψ b a) =
      ∑ c, (Nat.card {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S c} - 1) := by
  let K : ι → Set A := fun c =>
    {i | χ.point i ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ ∈ S c}
  apply cycleCharge_partition_of_isCycleOn (χ.transitionRatio ψ b a) K
  · intro c
    exact transitionRatio_isCycleOn_of_connected_patches hf χ ψ a b haB hbB hU hV
      hUB hVB (hCover c) (hTransition c) (hClopen c)
  · intro i
    exact hExhaust (χ.point i _) (χ.point_projects i _)
  · intro c d hcd
    exact (hDisjoint c d hcd).preimage (fun i => χ.point i _)

end NLAChartBlockCharge

end

/-! Constructed relatively clopen covering and path-connected actual local sheet blocks over small punctured round balls. -/

noncomputable section

namespace NLALocalSheetBlocks

open Set Topology NLAProperCircleMonodromy NLAPowerMapMonodromy

def regularSheetSet {E X : Type*} (f : E → X) (B : Set X) (S : Set E) : Set (f ⁻¹' B) :=
  Subtype.val ⁻¹' S

def sheetMap {E X : Type*} (f : E → X) (B : Set X) (S : Set E)
    (z : regularSheetSet f B S) : B := B.restrictPreimage f z.val

theorem regularSheetSet_open {E X : Type*} [TopologicalSpace E] (f : E → X)
    (B : Set X) (S : Set E) (hS : IsOpen S) : IsOpen (regularSheetSet f B S) :=
  hS.preimage continuous_subtype_val

theorem regularSheetSet_isClopen {E X ι : Type*} [TopologicalSpace E]
    (f : E → X) (B : Set X) (S : ι → Set E)
    (hOpen : ∀ i, IsOpen (S i))
    (hDisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hCover : ∀ z : E, f z ∈ B → ∃ i, z ∈ S i) (i : ι) :
    IsClopen (regularSheetSet f B (S i)) := by
  classical
  have hComp : (regularSheetSet f B (S i))ᶜ =
      ⋃ j : {j : ι // j ≠ i}, regularSheetSet f B (S j.val) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := hCover z.val z.property
      have hji : j ≠ i := by rintro rfl; exact hz hj
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      intro hi
      exact Set.disjoint_left.mp (hDisj j.val i j.property) hj hi
  have hOpenComp : IsOpen (regularSheetSet f B (S i))ᶜ := by
    rw [hComp]
    exact isOpen_iUnion (fun j => regularSheetSet_open f B (S j.val) (hOpen j.val))
  exact ⟨by simpa only [compl_compl] using hOpenComp.isClosed_compl,
    regularSheetSet_open f B (S i) (hOpen i)⟩

theorem restriction_fiber_finite {E : Type*} (f : E → ℂ)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (B : Set ℂ) (y : B) :
    ((B.restrictPreimage f) ⁻¹' {y}).Finite := by
  classical
  letI := (hfin y.val).fintype
  letI := Fintype.ofEquiv (f ⁻¹' {y.val}) (restrictionFiberEquiv f B y)
  exact Set.toFinite _

theorem sheetMap_isCoveringMap {E : Type*} [TopologicalSpace E] [T2Space E]
    (f : E → ℂ) (hf : IsProperMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (B : Set ℂ) (hp : IsCoveringMap (B.restrictPreimage f))
    (S : Set E) (hS : IsClopen (regularSheetSet f B S)) :
    IsCoveringMap (sheetMap f B S) := by
  exact NLAComponentMonodromy.covering_restrict_clopen hp
    (NLAComponentMonodromy.proper_restrictPreimage_of_finite_fibers hf hfin B)
    (restriction_fiber_finite f hfin B) _ hS

theorem exists_proper_sheet_ball {E : Type*} [MetricSpace E]
    (f : E → ℂ) (hf : IsProperMap f) (t : ℂ) (C : Set E) (hC : C.Finite)
    (hFiber : f ⁻¹' {t} = C) (U : E → Set E)
    (hU : ∀ c ∈ C, IsOpen (U c)) (hCenters : ∀ c ∈ C, c ∈ U c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε → ∀ c : C,
      IsClopen (regularSheetSet f (puncturedBall t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) := by
  obtain ⟨W, hW, ht, hExhaust⟩ := NLAProperFiberCharts.properMap_finite_chart_exhaustion
    f hf t C hC hFiber U hU hCenters
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ht)
  refine ⟨ε, hε, ?_⟩
  intro r hr hrε c
  apply regularSheetSet_isClopen f (puncturedBall t r)
    (fun c : C => NLAProperFiberCharts.disjointChart C U c.val)
  · exact fun c => NLAProperFiberCharts.disjointChart_open C hC U c.val (hU _ c.property)
  · intro c d hcd
    exact NLAProperFiberCharts.disjointChart_pairwise_disjoint C U c.val d.val
      c.property d.property (fun h => hcd (Subtype.ext h))
  · intro z hz
    obtain ⟨c, hc, _⟩ := hExhaust z (hBall (Metric.ball_subset_ball hrε hz.1))
    exact ⟨c, hc⟩

theorem exists_proper_sheet_coverings {E : Type*} [MetricSpace E]
    (f : E → ℂ) (hf : IsProperMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (t : ℂ) (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t} = C)
    (U : E → Set E) (hU : ∀ c ∈ C, IsOpen (U c)) (hCenters : ∀ c ∈ C, c ∈ U c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      ∀ hp : IsCoveringMap ((puncturedBall t r).restrictPreimage f), ∀ c : C,
        IsClopen (regularSheetSet f (puncturedBall t r)
          (NLAProperFiberCharts.disjointChart C U c.val)) ∧
        IsCoveringMap (sheetMap f (puncturedBall t r)
          (NLAProperFiberCharts.disjointChart C U c.val)) := by
  obtain ⟨ε, hε, hClopen⟩ := exists_proper_sheet_ball f hf t C hC hFiber U hU hCenters
  refine ⟨ε, hε, ?_⟩
  intro r hr hrε hp c
  have hS := hClopen r hr hrε c
  exact ⟨hS, sheetMap_isCoveringMap f hf hfin _ hp _ hS⟩

theorem perm_intertwines_pow {A B : Type*} (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    (L : A → B) (h : ∀ a, τ (L a) = L (σ a)) (k : ℕ) (a : A) :
    (τ ^ k) (L a) = L ((σ ^ k) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, h, pow_succ', Equiv.Perm.mul_apply]

theorem exists_sheet_fiber_equiv {E A : Type*} (f : E → ℂ) (B : Set ℂ) (S : Set E)
    (y : B) (L : A ↪ f ⁻¹' {y.val})
    (hRange : range L = {z : f ⁻¹' {y.val} | z.val ∈ S}) :
    ∃ e : A ≃ sheetMap f B S ⁻¹' {y}, ∀ a, (e a).val.val.val = (L a).val := by
  have hMem : ∀ a, (L a).val ∈ S := by
    intro a
    have h : L a ∈ range L := ⟨a, rfl⟩
    rw [hRange] at h
    exact h
  let g : A → sheetMap f B S ⁻¹' {y} := fun a =>
    ⟨⟨⟨(L a).val, by change f (L a).val ∈ B; rw [show f (L a).val = y.val from (L a).property]; exact y.property⟩,
        hMem a⟩, by apply Subtype.ext; exact (L a).property⟩
  have hInjective : Function.Injective g := by
    intro a b h
    apply L.injective
    apply Subtype.ext
    exact congrArg (fun z => z.val.val.val) h
  have hSurjective : Function.Surjective g := by
    intro z
    let v : f ⁻¹' {y.val} := ⟨z.val.val.val, congrArg Subtype.val z.property⟩
    have hv : v ∈ range L := by rw [hRange]; exact z.val.property
    obtain ⟨a, ha⟩ := hv
    refine ⟨a, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change (L a).val = z.val.val.val
    exact congrArg Subtype.val ha
  exact ⟨Equiv.ofBijective g ⟨hInjective, hSurjective⟩, fun _ => rfl⟩

/-- Actual single-chart lifts give a single actual monodromy orbit, hence
connectedness of the whole local covering. No local orbit or connectedness
witness is assumed. The chart center need not belong to the regular cover. -/
theorem pathConnectedSpace_of_chart_fiber_equiv {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p)
    (embed : E → ℂ) (hEmbed : IsEmbedding embed)
    (base : X → ℂ) (hBase : Function.Injective base) (F : ℂ → ℂ)
    (hComm : ∀ z : E, base (p z) = F (embed z))
    (y : X) (γ : Path y y) (t ξ : ℂ) (n : ℕ) (hn : n ≠ 0)
    (χ : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ) (δ : ℝ)
    (hNorm : ‖ξ‖ < δ)
    (hTarget : ∀ z : ℂ, ‖z‖ < δ → z ∈ χ.target ∧ χ.symm z ∈ V)
    (hPower : ∀ z ∈ V, (χ z) ^ n = F z - t)
    (hRange : ∀ z ∈ V, F z ∈ range base → z ∈ range embed)
    (hγ : ∀ θ, base (γ θ) = t + ξ ^ n * Complex.exp (turn θ.val))
    (L : PowerFiber n ≃ p ⁻¹' {y})
    (hL : ∀ a, embed (L a).val = χ.symm (ξ * a.val.val)) : PathConnectedSpace E := by
  classical
  letI := powerFiber_finite n hn
  let γ₀ := FundamentalGroup.fromPath (.mk γ)
  have hAction := NLAChartMonodromyOverBase.chart_monodromy_intertwines_over_base
    hp embed hEmbed base hBase F hComm y γ t ξ n hn χ V δ hNorm hTarget
    hPower hRange hγ L.toEmbedding hL
  have hPow := perm_intertwines_pow (powerMonodromy n hn) (hp.monodromyPerm y γ₀) L hAction
  apply NLACoverMonodromyConnected.pathConnectedSpace_of_single_monodromy_orbit hp y
    (L (rootFiberPoint n hn 0)) γ₀
  intro a b
  have hSame := (powerMonodromy_isCycleOn_univ n hn).2
    (mem_univ (L.symm a)) (mem_univ (L.symm b))
  obtain ⟨k, hk⟩ := hSame.exists_nat_pow_eq
  refine ⟨k, ?_⟩
  rw [map_pow]
  simpa only [L.apply_symm_apply] using (hPow k (L.symm a)).trans (congrArg L hk)

/-- A common sufficiently small punctured target ball has actual relatively
clopen, covering, path-connected sheet blocks, one for each actual center.
Neither the block topology nor its monodromy orbit is a supplied witness. -/
theorem exists_connected_proper_sheet_ball {E : Type*} [MetricSpace E]
    (embed : E ↪ ℂ) (hEmbed : IsOpenEmbedding embed)
    (f : E → ℂ) (hf : IsProperMap f) (hCont : Continuous f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (F : ℂ → ℂ) (hComm : ∀ z, f z = F (embed z))
    (t : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : IsCoveringMap ((puncturedBall t R).restrictPreimage f))
    (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t} = C)
    (χ : E → OpenPartialHomeomorph ℂ ℂ) (n : E → ℕ) (V : E → Set ℂ)
    (hn : ∀ c ∈ C, n c ≠ 0)
    (hV : ∀ c ∈ C, IsOpen (V c)) (hCenter : ∀ c ∈ C, embed c ∈ V c)
    (hVSource : ∀ c ∈ C, V c ⊆ (χ c).source)
    (hZero : ∀ c ∈ C, χ c (embed c) = 0)
    (hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = F z - t) :
    let U : E → Set E := fun c => embed ⁻¹' V c
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ r : ℝ, 0 < r → r ≤ ε → ∀ c : C,
      IsClopen (regularSheetSet f (puncturedBall t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      IsCoveringMap (sheetMap f (puncturedBall t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      PathConnectedSpace (regularSheetSet f (puncturedBall t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) := by
  classical
  dsimp only
  letI : Fintype C := hC.fintype
  let U : E → Set E := fun c => embed ⁻¹' V c
  let S : E → Set E := NLAProperFiberCharts.disjointChart C U
  let P : C → Set ℂ := fun c => embed '' S c.val
  have hU : ∀ c ∈ C, IsOpen (U c) := fun c hc => (hV c hc).preimage hEmbed.continuous
  have hP : ∀ c : C, IsOpen (P c) := fun c =>
    hEmbed.isOpenMap _ (NLAProperFiberCharts.disjointChart_open C hC U c.val (hU _ c.property))
  have hMem : ∀ c : C, embed c.val ∈ P c := fun c =>
    ⟨c.val, NLAProperFiberCharts.disjointChart_self_mem C U c.val (hCenter _ c.property), rfl⟩
  have hSubset : ∀ c : C, P c ⊆ V c.val := by
    intro c z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact NLAProperFiberCharts.disjointChart_subset C U c.val hx
  choose δ hδ hTarget using fun c : C => NLALocalPowerChartLoops.exists_chart_target_radius
    (χ c.val) (embed c.val) (hVSource _ c.property (hCenter _ c.property))
    (hZero _ c.property) (P c) (hP c) (hMem c)
  obtain ⟨ε₁, hε₁, hBlocks⟩ := NLAProperChartBlocks.exists_exhaustive_chart_blocks
    embed hEmbed f hf F hComm t C hC hFiber χ n V hn hV hCenter hVSource hZero hPower
  obtain ⟨ε₂, hε₂, hClopen⟩ := exists_proper_sheet_ball f hf t C hC hFiber U hU hCenter
  obtain ⟨ε₃, hε₃, hεBound⟩ := NLAChartFiberBlocks.exists_uniform_positive_radius
    (fun c : C => δ c ^ n c.val) (fun c => pow_pos (hδ c) _)
  let ε := min ε₁ (min ε₂ (min ε₃ R))
  have hεR : ε ≤ R := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hR)), hεR, ?_⟩
  intro r hr hrε c
  let B := puncturedBall t r
  have hBOpen : IsOpen (puncturedBall t R) := Metric.isOpen_ball.sdiff (isClosed_singleton)
  have hpOn := IsCoveringMapOn.of_isCoveringMap_restrictPreimage (puncturedBall t R) hBOpen
    (hBOpen.preimage hCont) hp
  have hBSub : B ⊆ puncturedBall t R := fun z hz =>
    ⟨Metric.ball_subset_ball (hrε.trans hεR) hz.1, hz.2⟩
  have hpB : IsCoveringMap (B.restrictPreimage f) :=
    (hpOn.mono hBSub).isCoveringMap_restrictPreimage
  have hS := hClopen r hr (hrε.trans ((min_le_right _ _).trans (min_le_left _ _))) c
  have hpS := sheetMap_isCoveringMap f hf hfin B hpB (S c.val) hS
  refine ⟨hS, hpS, ?_⟩
  let b : ℂ := (r / 2 : ℝ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  have hbR : ‖b‖ < r := by
    simpa only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)] using half_lt_self hr
  obtain ⟨ξ, hξ, L, hL, hLRange, _, _⟩ := hBlocks b hb
    (hbR.trans_le (hrε.trans (min_le_left _ _)))
  have hξNorm : ‖ξ c‖ < δ c := by
    by_contra hSmall
    have hLe := pow_le_pow_left₀ (hδ c).le (le_of_not_gt hSmall) (n c.val)
    have hNormPow : ‖ξ c‖ ^ n c.val = ‖b‖ := by rw [← norm_pow, (hξ c).2]
    have hbδ : ‖b‖ < δ c ^ n c.val :=
      (hbR.trans_le (hrε.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))).trans_le (hεBound c)
    exact (not_le_of_gt hbδ) (hLe.trans_eq hNormPow)
  let y : B := circlePoint t b r hb hbR
  obtain ⟨eSheet, heSheet⟩ := exists_sheet_fiber_equiv f B (S c.val) y (L c) (hLRange c)
  letI : PathConnectedSpace B :=
    isPathConnected_iff_pathConnectedSpace.mp
      (NLAPlanePunctures.ball_diff_finite_isPathConnected t r hr {t} (finite_singleton t))
  apply pathConnectedSpace_of_chart_fiber_equiv hpS
    (fun z : regularSheetSet f B (S c.val) => embed z.val.val)
    (hEmbed.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
    Subtype.val Subtype.coe_injective F (fun z => hComm z.val.val)
    y (circleLoop t b r hb hbR) t (ξ c) (n c.val) (hn _ c.property)
    (χ c.val) (P c) (δ c) hξNorm (hTarget c)
    (fun z hz => hPower _ c.property z (hSubset c hz)) _ _ eSheet _
  · intro z hz hBaseRange
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨v, hv⟩ := hBaseRange
    refine ⟨⟨⟨x, ?_⟩, hx⟩, hxz⟩
    change f x ∈ B
    rw [hComm, hxz, ← hv]
    exact v.property
  · intro θ
    change t + b * Complex.exp (turn θ.val) = _
    rw [(hξ c).2]
  · intro a
    exact (congrArg embed (heSheet a)).trans (hL c a)

end NLALocalSheetBlocks

end

/-! Exact actual support and cycle-factor relabeling preserves monodromy ramification charge. -/

noncomputable section

namespace NLAMonodromyChargeTransport

open Set Equiv
open scoped Classical

def fullSubtypeEquiv {α β : Type*} (e : α ≃ β) : α ≃ (Set.univ : Set β) where
  toFun a := ⟨e a, trivial⟩
  invFun b := e.symm b.val
  left_inv a := e.symm_apply_apply a
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

theorem full_extend_eq_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    σ.extendDomain (fullSubtypeEquiv e) = e.permCongr σ := by
  classical
  ext b
  rw [Perm.extendDomain_apply_subtype (h := show b ∈ (Set.univ : Set β) from trivial)]
  rfl

theorem isCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (hσ : σ.IsCycle) :
    (e.permCongr σ).IsCycle := by
  rw [← full_extend_eq_permCongr]
  exact hσ.extendDomain (fullSubtypeEquiv e)

theorem support_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).support = σ.support.map e.toEmbedding := by
  classical
  ext b
  rw [Perm.mem_support, Finset.mem_map]
  constructor
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    apply Perm.mem_support.mpr
    intro he
    exact hb (by simp only [Equiv.permCongr_apply, he, Equiv.apply_symm_apply])
  · rintro ⟨a, ha, rfl⟩
    change e (σ (e.symm (e a))) ≠ e a
    rw [Equiv.symm_apply_apply]
    exact fun he => (Perm.mem_support.mp ha) (e.injective he)

theorem cycleFactor_permCongr_mem {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ c : Perm α) (hc : c ∈ σ.cycleFactorsFinset) :
    e.permCongr c ∈ (e.permCongr σ).cycleFactorsFinset := by
  classical
  obtain ⟨hCycle, hAgree⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  apply Perm.mem_cycleFactorsFinset_iff.mpr
  refine ⟨isCycle_permCongr e c hCycle, ?_⟩
  intro b hb
  have ha : e.symm b ∈ c.support := by
    apply Perm.mem_support.mpr
    intro he
    exact (Perm.mem_support.mp hb) (by
      simp only [Equiv.permCongr_apply, he, Equiv.apply_symm_apply])
  exact congrArg e (hAgree _ ha)

theorem cycleFactors_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).cycleFactorsFinset = σ.cycleFactorsFinset.map e.permCongr.toEmbedding := by
  classical
  ext c
  constructor
  · intro hc
    refine Finset.mem_map.mpr ⟨e.permCongr.symm c, ?_, e.permCongr.apply_symm_apply c⟩
    have h := cycleFactor_permCongr_mem e.symm (e.permCongr σ) c hc
    simpa only [← Equiv.permCongr_symm, Equiv.symm_apply_apply] using h
  · intro hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    exact cycleFactor_permCongr_mem e σ d hd

theorem ramificationCost_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) :
    NLAMonodromyCount.ramificationCost (e.permCongr σ) = NLAMonodromyCount.ramificationCost σ := by
  classical
  unfold NLAMonodromyCount.ramificationCost
  rw [cycleFactors_permCongr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro c hc
  change (e.permCongr c).support.card - 1 = c.support.card - 1
  rw [support_permCongr, Finset.card_map]

/-- An actual fiber equivalence intertwining the actual permutations
preserves their exact cycle charge; no charge equality is assumed. -/
theorem ramificationCost_eq_of_intertwining {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) (τ : Perm β) (h : ∀ a, τ (e a) = e (σ a)) :
    NLAMonodromyCount.ramificationCost τ = NLAMonodromyCount.ramificationCost σ := by
  have he : τ = e.permCongr σ := by
    ext b
    simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using h (e.symm b)
  rw [he]
  exact ramificationCost_permCongr e σ

end NLAMonodromyChargeTransport

end

/-! Actual zero-root partition degree equals every actual regular component covering-fiber degree. -/

noncomputable section

namespace NLAComponentZeroDegree

open Set NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLAFiniteDiskComponents

/-- The zero-root partition degree is exactly the degree of the already
constructed actual regular-component covering at zero. -/
def componentZeroFiberEquiv (p q : Polynomial ℂ) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) (z₀ : diskPreimage p q r) :
    (zeroComponent p q r hr ⁻¹' {ConnectedComponents.mk z₀}) ≃
      (componentRegularMap p q r z₀ ⁻¹'
        {(⟨0, by simpa using hr, hZeroRegular⟩ : diskRegularValues p q r)}) where
  toFun a := by
    let v : rationalMap p q ⁻¹' diskRegularValues p q r :=
      ⟨a.val.val, by
        change rationalMap p q a.val.val ∈ Metric.ball (0 : ℂ) r ∧
          rationalMap p q a.val.val ∈ regularValues p q
        rw [show rationalMap p q a.val.val = 0 from a.val.property]
        exact ⟨by simpa using hr, hZeroRegular⟩⟩
    have hComponent : diskRegularForget p q r v ∈ connectedComponent z₀ := by
      have h := ConnectedComponents.coe_eq_coe'.mp a.property
      exact h
    refine ⟨⟨v, hComponent⟩, ?_⟩
    apply Subtype.ext
    exact a.val.property
  invFun z := by
    let a : rationalMap p q ⁻¹' {(0 : ℂ)} :=
      ⟨z.val.val.val, congrArg Subtype.val z.property⟩
    refine ⟨a, ?_⟩
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact z.val.property
  left_inv _ := rfl
  right_inv _ := rfl

theorem component_degree_eq_cover_fiber_card (p q : Polynomial ℂ) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) (z₀ : diskPreimage p q r) :
    Nat.card (zeroComponent p q r hr ⁻¹' {ConnectedComponents.mk z₀}) =
      Nat.card (componentRegularMap p q r z₀ ⁻¹'
        {(⟨0, by simpa using hr, hZeroRegular⟩ : diskRegularValues p q r)}) :=
  Nat.card_congr (componentZeroFiberEquiv p q r hr hZeroRegular z₀)

theorem component_degree_eq_regular_fiber_card (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (r : ℝ) (hr : 0 < r)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) (z₀ : diskPreimage p q r)
    (x : diskRegularValues p q r) :
    Nat.card (zeroComponent p q r hr ⁻¹' {ConnectedComponents.mk z₀}) =
      Nat.card (componentRegularMap p q r z₀ ⁻¹' {x}) :=
  (component_degree_eq_cover_fiber_card p q r hr hZeroRegular z₀).trans
    (componentRegularMap_fiber_card_constant p q hq hdeg hcop r z₀ _ x)

end NLAComponentZeroDegree

end

/-! Exact moving-discriminant multiplicity equals the distinct actual pencil-root ramification charge. -/

noncomputable section

namespace NLADiscriminantFiberCharge

open Polynomial Set
open scoped BigOperators Classical

theorem critical_order_eq_pencil_charge (f q : Polynomial ℂ) (hcop : IsCoprime f q)
    (t w : ℂ) (hP : f - C t * q ≠ 0) (hRoot : (f - C t * q).IsRoot w) :
    (NLACriticalResultant.criticalPolynomial f q).rootMultiplicity w =
      (f - C t * q).rootMultiplicity w - 1 := by
  have hq : q.eval w ≠ 0 := NLARationalCover.fiber_root_no_pole f q hcop t w hRoot
  simpa only [NLACriticalResultant.criticalPolynomial, NLALocalRamification.criticalPolynomial] using
    (NLALocalRamification.pencil_critical_rootMultiplicity f q t w hP hRoot hq).2.2

/-- The critical-point sum and the distinct pencil-root charge sum agree
exactly, including all points sharing one critical value and all regular roots. -/
theorem critical_sum_eq_pencil_charge (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) (t : ℂ) :
    (∑ w ∈ (NLACriticalResultant.criticalPolynomial f q).roots.toFinset,
      if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t
        then (NLACriticalResultant.criticalPolynomial f q).rootMultiplicity w else 0) =
      ∑ w ∈ (f - C t * q).roots.toFinset, ((f - C t * q).rootMultiplicity w - 1) := by
  let P := f - C t * q
  let R := NLACriticalResultant.criticalPolynomial f q
  let A := R.roots.toFinset
  let B := P.roots.toFinset
  let a : ℂ → ℕ := fun w => if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t then R.rootMultiplicity w else 0
  let b : ℂ → ℕ := fun w => P.rootMultiplicity w - 1
  have hP : P ≠ 0 := (NLACriticalResultant.pencil_monic f q hf hdeg t).ne_zero
  have hR : R ≠ 0 := NLACriticalResultant.criticalPolynomial_ne_zero f q hdeg hcop
  have hRoot : ∀ w ∈ B, P.IsRoot w := fun w hw => (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hw)
  have hAtB : ∀ w ∈ B, a w = b w := by
    intro w hw
    have hq := NLARationalCover.fiber_root_no_pole f q hcop t w (hRoot w hw)
    have hValue : f.eval w / q.eval w = t := by
      apply (div_eq_iff hq).mpr
      exact sub_eq_zero.mp (by simpa only [P, Polynomial.IsRoot, eval_sub, eval_mul, eval_C] using hRoot w hw)
    dsimp only [a, b]
    rw [ite_eq_left ⟨hq, hValue⟩]
    exact critical_order_eq_pencil_charge f q hcop t w hP (hRoot w hw)
  have hSumA : (∑ w ∈ A ∩ B, a w) = ∑ w ∈ A, a w := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro w hw hNot
    dsimp only [a]
    split_ifs with h
    · have hwB : w ∈ B := by
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hP).mpr
        simpa only [P, Polynomial.IsRoot, eval_sub, eval_mul, eval_C] using
          sub_eq_zero.mpr ((div_eq_iff h.1).mp h.2)
      exact False.elim (hNot (Finset.mem_inter.mpr ⟨hw, hwB⟩))
    · rfl
  have hSumB : (∑ w ∈ A ∩ B, b w) = ∑ w ∈ B, b w := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro w hw hNot
    have hwA : w ∉ A := fun h => hNot (Finset.mem_inter.mpr ⟨h, hw⟩)
    have hNotRoot : ¬ R.IsRoot w := by
      intro h
      exact hwA (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h))
    rw [← hAtB w hw]
    dsimp only [a]
    rw [Polynomial.rootMultiplicity_eq_zero hNotRoot]
    simp
  change (∑ w ∈ A, a w) = ∑ w ∈ B, b w
  rw [← hSumA, ← hSumB]
  apply Finset.sum_congr rfl
  intro w hw
  exact hAtB w (Finset.mem_inter.mp hw).2

theorem moving_discriminant_eq_pencil_charge (f q : Polynomial ℂ) (hf : f.Monic)
    (hdeg : q.natDegree < f.natDegree) (hcop : IsCoprime f q) (t : ℂ) :
    (NLACriticalResultant.movingDiscriminantPolynomial f q).rootMultiplicity t =
      ∑ w ∈ (f - C t * q).roots.toFinset, ((f - C t * q).rootMultiplicity w - 1) :=
  (NLACriticalResultant.movingDiscriminantPolynomial_rootMultiplicity f q hf hdeg hcop t).trans
    (critical_sum_eq_pencil_charge f q hf hdeg hcop t)

end NLADiscriminantFiberCharge

end

/-! Actual connected local sheet blocks and every-fiber order on nested path-connected punctured neighborhoods. -/

noncomputable section

namespace NLAGeneralSheetBlocks

open Set Topology NLAPowerMapMonodromy NLAProperCircleMonodromy NLALocalSheetBlocks

theorem fiber_equiv_of_path_connected_base {E X A : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) (x : X) (e : A ≃ p ⁻¹' {x}) (y : X) :
    Nonempty (A ≃ p ⁻¹' {y}) := by
  let γ := PathConnectedSpace.somePath x y
  exact ⟨e.trans (Equiv.ofBijective (hp.monodromy (.mk γ)) (hp.monodromy_bijective (.mk γ)))⟩

theorem card_eq_of_power_fiber_equiv {A : Type*} (n : ℕ) (hn : n ≠ 0)
    (e : PowerFiber n ≃ A) : Nat.card A = n :=
  (Nat.card_congr e.symm).trans (powerFiber_nat_card n hn)

/-- D may be the inverse image of a small round ball under an arbitrary base
homeomorphism. The tiny original circle used in the proof is constructed
inside D; no claim that the homeomorphism preserves circles is needed. -/
theorem exists_connected_proper_sheet_neighborhoods {E : Type*} [MetricSpace E]
    (embed : E ↪ ℂ) (hEmbed : IsOpenEmbedding embed)
    (f : E → ℂ) (hf : IsProperMap f) (hCont : Continuous f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (F : ℂ → ℂ) (hComm : ∀ z, f z = F (embed z))
    (t : ℂ) (R : ℝ) (hR : 0 < R)
    (hp : IsCoveringMap ((puncturedBall t R).restrictPreimage f))
    (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t} = C)
    (χ : E → OpenPartialHomeomorph ℂ ℂ) (n : E → ℕ) (V : E → Set ℂ)
    (hn : ∀ c ∈ C, n c ≠ 0)
    (hV : ∀ c ∈ C, IsOpen (V c)) (hCenter : ∀ c ∈ C, embed c ∈ V c)
    (hVSource : ∀ c ∈ C, V c ⊆ (χ c).source)
    (hZero : ∀ c ∈ C, χ c (embed c) = 0)
    (hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = F z - t) :
    let U : E → Set E := fun c => embed ⁻¹' V c
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ D : Set ℂ, IsPathConnected D →
      D ⊆ puncturedBall t ε → (∃ ρ : ℝ, 0 < ρ ∧ puncturedBall t ρ ⊆ D) → ∀ c : C,
      IsClopen (regularSheetSet f D (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      IsCoveringMap (sheetMap f D (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      PathConnectedSpace (regularSheetSet f D (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      (∀ y : D, Nonempty (PowerFiber (n c.val) ≃
        sheetMap f D (NLAProperFiberCharts.disjointChart C U c.val) ⁻¹' {y})) ∧
      ∀ y : D, Nat.card (sheetMap f D (NLAProperFiberCharts.disjointChart C U c.val) ⁻¹' {y}) = n c.val := by
  classical
  dsimp only
  letI : Fintype C := hC.fintype
  let U : E → Set E := fun c => embed ⁻¹' V c
  let S : E → Set E := NLAProperFiberCharts.disjointChart C U
  let P : C → Set ℂ := fun c => embed '' S c.val
  have hU : ∀ c ∈ C, IsOpen (U c) := fun c hc => (hV c hc).preimage hEmbed.continuous
  have hP : ∀ c : C, IsOpen (P c) := fun c =>
    hEmbed.isOpenMap _ (NLAProperFiberCharts.disjointChart_open C hC U c.val (hU _ c.property))
  have hMem : ∀ c : C, embed c.val ∈ P c := fun c =>
    ⟨c.val, NLAProperFiberCharts.disjointChart_self_mem C U c.val (hCenter _ c.property), rfl⟩
  have hSubset : ∀ c : C, P c ⊆ V c.val := by
    intro c z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact NLAProperFiberCharts.disjointChart_subset C U c.val hx
  choose δ hδ hTarget using fun c : C => NLALocalPowerChartLoops.exists_chart_target_radius
    (χ c.val) (embed c.val) (hVSource _ c.property (hCenter _ c.property))
    (hZero _ c.property) (P c) (hP c) (hMem c)
  obtain ⟨ε₁, hε₁, hBlocks⟩ := NLAProperChartBlocks.exists_exhaustive_chart_blocks
    embed hEmbed f hf F hComm t C hC hFiber χ n V hn hV hCenter hVSource hZero hPower
  obtain ⟨ε₂, hε₂, hClopen⟩ := exists_proper_sheet_ball f hf t C hC hFiber U hU hCenter
  obtain ⟨ε₃, hε₃, hεBound⟩ := NLAChartFiberBlocks.exists_uniform_positive_radius
    (fun c : C => δ c ^ n c.val) (fun c => pow_pos (hδ c) _)
  let ε := min ε₁ (min ε₂ (min ε₃ R))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hR))
  have hεR : ε ≤ R := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε, hεR, ?_⟩
  intro D hD hDSub hInner c
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp hD
  have hBOpen : IsOpen (puncturedBall t R) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hpOn := IsCoveringMapOn.of_isCoveringMap_restrictPreimage (puncturedBall t R) hBOpen
    (hBOpen.preimage hCont) hp
  have hDSubR : D ⊆ puncturedBall t R := fun z hz =>
    ⟨Metric.ball_subset_ball hεR (hDSub hz).1, (hDSub hz).2⟩
  have hpD : IsCoveringMap (D.restrictPreimage f) :=
    (hpOn.mono hDSubR).isCoveringMap_restrictPreimage
  have hOuter := hClopen ε hε ((min_le_right _ _).trans (min_le_left _ _)) c
  have hS : IsClopen (regularSheetSet f D (S c.val)) :=
    hOuter.preimage (continuous_subtype_val.subtype_mk
      (fun z : f ⁻¹' D => hDSub z.property))
  have hpS := sheetMap_isCoveringMap f hf hfin D hpD (S c.val) hS
  obtain ⟨ρ₀, hρ₀, hρ₀D⟩ := hInner
  let ρ := min ρ₀ ε
  have hρ : 0 < ρ := lt_min hρ₀ hε
  have hρD : puncturedBall t ρ ⊆ D := fun z hz =>
    hρ₀D ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  let b : ℂ := (ρ / 2 : ℝ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hρ).ne'
  have hbρ : ‖b‖ < ρ := by
    simpa only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)] using half_lt_self hρ
  have hbε : ‖b‖ < ε := hbρ.trans_le (min_le_right _ _)
  obtain ⟨ξ, hξ, L, hL, hLRange, _, _⟩ :=
    hBlocks b hb (hbε.trans_le (min_le_left _ _))
  have hξNorm : ‖ξ c‖ < δ c := by
    by_contra hSmall
    have hLe := pow_le_pow_left₀ (hδ c).le (le_of_not_gt hSmall) (n c.val)
    have hNormPow : ‖ξ c‖ ^ n c.val = ‖b‖ := by rw [← norm_pow, (hξ c).2]
    have hbδ : ‖b‖ < δ c ^ n c.val :=
      (hbε.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))).trans_le (hεBound c)
    exact (not_le_of_gt hbδ) (hLe.trans_eq hNormPow)
  let y : D := ⟨t + b, hρD (circlePoint t b ρ hb hbρ).property⟩
  let incl : puncturedBall t ρ → D := fun z => ⟨z.val, hρD z.property⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  let γ : Path y y := (circleLoop t b ρ hb hbρ).map hIncl
  obtain ⟨eSheet, heSheet⟩ := exists_sheet_fiber_equiv f D (S c.val) y (L c) (hLRange c)
  have hConnected : PathConnectedSpace (regularSheetSet f D (S c.val)) := by
    apply pathConnectedSpace_of_chart_fiber_equiv hpS
      (fun z : regularSheetSet f D (S c.val) => embed z.val.val)
      (hEmbed.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
      Subtype.val Subtype.coe_injective F (fun z => hComm z.val.val)
      y γ t (ξ c) (n c.val) (hn _ c.property) (χ c.val) (P c) (δ c) hξNorm (hTarget c)
      (fun z hz => hPower _ c.property z (hSubset c hz)) _ _ eSheet _
    · intro z hz hBaseRange
      obtain ⟨x, hx, hxz⟩ := hz
      obtain ⟨v, hv⟩ := hBaseRange
      refine ⟨⟨⟨x, ?_⟩, hx⟩, hxz⟩
      change f x ∈ D
      rw [hComm, hxz, ← hv]
      exact v.property
    · intro θ
      change t + b * Complex.exp (turn θ.val) = _
      rw [(hξ c).2]
    · intro a
      exact (congrArg embed (heSheet a)).trans (hL c a)
  have hAll : ∀ v : D, Nonempty (PowerFiber (n c.val) ≃ sheetMap f D (S c.val) ⁻¹' {v}) :=
    fun v => fiber_equiv_of_path_connected_base hpS y eSheet v
  refine ⟨hS, hpS, hConnected, hAll, ?_⟩
  intro v
  obtain ⟨e⟩ := hAll v
  exact card_eq_of_power_fiber_equiv (n c.val) (hn _ c.property) e

end NLAGeneralSheetBlocks

end

/-! Derived nested punctured neighborhoods for arbitrary open-domain plane homeomorphisms. -/

noncomputable section

namespace NLAHomeomorphicNeighborhoods

open Set Filter Topology Metric

def transportedPuncturedBall {U : Set ℂ} (τ : U ≃ₜ ℂ) (t : U) (r : ℝ) : Set ℂ :=
  Subtype.val '' (τ ⁻¹' (Metric.ball (τ t) r \ {τ t}))

theorem transportedPuncturedBall_isPathConnected {U : Set ℂ} (τ : U ≃ₜ ℂ)
    (t : U) (r : ℝ) (hr : 0 < r) : IsPathConnected (transportedPuncturedBall τ t r) := by
  have hImage : transportedPuncturedBall τ t r =
      (fun y : ℂ => (τ.symm y).val) '' (Metric.ball (τ t) r \ {τ t}) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨τ u, hu, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨τ.symm y, by simpa only [mem_preimage, τ.apply_symm_apply] using hy, rfl⟩
  rw [hImage]
  exact (NLAPlanePunctures.ball_diff_finite_isPathConnected (τ t) r hr {τ t}
    (finite_singleton _)).image (continuous_subtype_val.comp τ.symm.continuous)

theorem exists_outer_radius {U : Set ℂ} (τ : U ≃ₜ ℂ) (t : U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r ≤ r₀ →
      transportedPuncturedBall τ t r ⊆ Metric.ball t.val ε \ {t.val} := by
  let g : ℂ → ℂ := fun y => (τ.symm y).val
  have hCont : Continuous g := continuous_subtype_val.comp τ.symm.continuous
  have ht : g (τ t) ∈ Metric.ball t.val ε := by simpa only [g, τ.symm_apply_apply] using mem_ball_self hε
  have hNear : ∀ᶠ y in nhds (τ t), g y ∈ Metric.ball t.val ε :=
    hCont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ht)
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨r₀, hr₀, ?_⟩
  intro r hrr z hz
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨?_, ?_⟩
  · have h := hBall (Metric.ball_subset_ball hrr hu.1)
    change g (τ u) ∈ Metric.ball t.val ε at h
    simpa only [g, τ.symm_apply_apply] using h
  · change u.val ≠ t.val
    intro h
    exact hu.2 (congrArg τ (Subtype.ext h))

theorem exists_inner_radius {U : Set ℂ} (hU : IsOpen U) (τ : U ≃ₜ ℂ)
    (t : U) (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball t.val ρ \ {t.val} ⊆ transportedPuncturedBall τ t r := by
  let W : Set ℂ := Subtype.val '' (τ ⁻¹' Metric.ball (τ t) r)
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage τ.continuous)
  have ht : t.val ∈ W := ⟨t, mem_ball_self hr, rfl⟩
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ht)
  refine ⟨ρ, hρ, ?_⟩
  intro z hz
  obtain ⟨u, hu, huz⟩ := hBall hz.1
  refine ⟨u, ⟨hu, ?_⟩, huz⟩
  change τ u ≠ τ t
  intro heq
  exact hz.2 (huz.symm.trans (congrArg Subtype.val (τ.injective heq)))

/-- These are precisely the three geometric guards required by the generic-D
connected-sheet theorem. In particular, the original tiny circle is contained
in the transported neighborhood, without being its geometric boundary. -/
theorem exists_nested_punctured_neighborhoods {U : Set ℂ} (hU : IsOpen U)
    (τ : U ≃ₜ ℂ) (t : U) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      IsPathConnected (transportedPuncturedBall τ t r) ∧
      transportedPuncturedBall τ t r ⊆ Metric.ball t.val ε \ {t.val} ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball t.val ρ \ {t.val} ⊆ transportedPuncturedBall τ t r := by
  obtain ⟨r₀, hr₀, hOuter⟩ := exists_outer_radius τ t ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr
  exact ⟨transportedPuncturedBall_isPathConnected τ t r hr, hOuter r hrr,
    exists_inner_radius hU τ t r hr⟩

end NLAHomeomorphicNeighborhoods

end

/-! Actual connected local sheet blocks and exact fiber orders on transported target neighborhoods. -/

noncomputable section

namespace NLATransportedSheetBlocks

open Set Topology NLAPowerMapMonodromy NLALocalSheetBlocks NLAHomeomorphicNeighborhoods

theorem exists_connected_transported_sheet_neighborhoods {E : Type*} [MetricSpace E]
    (embed : E ↪ ℂ) (hEmbed : IsOpenEmbedding embed)
    (f : E → ℂ) (hf : IsProperMap f) (hCont : Continuous f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (F : ℂ → ℂ) (hComm : ∀ z, f z = F (embed z))
    (Z : Set ℂ) (hZ : IsOpen Z) (τ : Z ≃ₜ ℂ) (t : Z)
    (R : ℝ) (hR : 0 < R)
    (hp : IsCoveringMap ((NLAProperCircleMonodromy.puncturedBall t.val R).restrictPreimage f))
    (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t.val} = C)
    (χ : E → OpenPartialHomeomorph ℂ ℂ) (n : E → ℕ) (V : E → Set ℂ)
    (hn : ∀ c ∈ C, n c ≠ 0)
    (hV : ∀ c ∈ C, IsOpen (V c)) (hCenter : ∀ c ∈ C, embed c ∈ V c)
    (hVSource : ∀ c ∈ C, V c ⊆ (χ c).source)
    (hZero : ∀ c ∈ C, χ c (embed c) = 0)
    (hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = F z - t.val) :
    let U : E → Set E := fun c => embed ⁻¹' V c
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ c : C,
      IsClopen (regularSheetSet f (transportedPuncturedBall τ t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      IsCoveringMap (sheetMap f (transportedPuncturedBall τ t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      PathConnectedSpace (regularSheetSet f (transportedPuncturedBall τ t r)
        (NLAProperFiberCharts.disjointChart C U c.val)) ∧
      (∀ y : transportedPuncturedBall τ t r, Nonempty (PowerFiber (n c.val) ≃
        sheetMap f (transportedPuncturedBall τ t r)
          (NLAProperFiberCharts.disjointChart C U c.val) ⁻¹' {y})) ∧
      ∀ y : transportedPuncturedBall τ t r,
        Nat.card (sheetMap f (transportedPuncturedBall τ t r)
          (NLAProperFiberCharts.disjointChart C U c.val) ⁻¹' {y}) = n c.val := by
  obtain ⟨ε, hε, _, hBlocks⟩ := NLAGeneralSheetBlocks.exists_connected_proper_sheet_neighborhoods
    embed hEmbed f hf hCont hfin F hComm t.val R hR hp C hC hFiber χ n V
    hn hV hCenter hVSource hZero hPower
  obtain ⟨r₀, hr₀, hNested⟩ := exists_nested_punctured_neighborhoods hZ τ t ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr c
  obtain ⟨hPath, hOuter, hInner⟩ := hNested r hr hrr
  exact hBlocks (transportedPuncturedBall τ t r) hPath hOuter hInner c

end NLATransportedSheetBlocks

end

/-! Constructed actual polynomial power charts and transported sheet blocks inside prescribed open neighborhoods. -/

noncomputable section

namespace NLARationalTransportedBlocks

open Set Topology Polynomial NLAProperRationalMap NLARationalCover
open NLAPowerMapMonodromy NLALocalSheetBlocks NLAHomeomorphicNeighborhoods

def rationalChartData (p q : Polynomial ℂ) (t : ℂ) (A : PoleFreeDomain q → Set ℂ)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ) : Prop :=
  ∀ c ∈ rationalMap p q ⁻¹' {t},
    1 ≤ (fiberPolynomial p q t).rootMultiplicity c.val ∧
    IsOpen (V c) ∧ c.val ∈ V c ∧ V c ⊆ (χ c).source ∧ V c ⊆ A c ∧
    (∀ z ∈ V c, q.eval z ≠ 0) ∧ χ c c.val = 0 ∧ AnalyticOnNhd ℂ (χ c) (V c) ∧
    deriv (χ c) c.val ≠ 0 ∧ ∀ z ∈ V c,
      (χ c z) ^ ((fiberPolynomial p q t).rootMultiplicity c.val) = rationalValue p q z - t

def rationalCell (p q : Polynomial ℂ) (t : ℂ) (V : PoleFreeDomain q → Set ℂ)
    (c : PoleFreeDomain q) : Set (PoleFreeDomain q) :=
  NLAProperFiberCharts.disjointChart (rationalMap p q ⁻¹' {t})
    (fun z => Subtype.val ⁻¹' V z) c

theorem exists_actual_power_charts_within (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (t : ℂ) (A : PoleFreeDomain q → Set ℂ)
    (hA : ∀ c ∈ rationalMap p q ⁻¹' {t}, IsOpen (A c))
    (hCenter : ∀ c ∈ rationalMap p q ⁻¹' {t}, c.val ∈ A c) :
    ∃ χ V, rationalChartData p q t A χ V := by
  classical
  let C := rationalMap p q ⁻¹' {t}
  choose χ V hOpen hMem hSource hPole hZero hAnalytic hDerivative hPower using
    fun z : C => (NLARationalCircleMonodromy.actual_fiber_local_power_charts p q hdeg t z).2
  let χE : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ := fun z =>
    if hz : z ∈ C then χ ⟨z, hz⟩ else OpenPartialHomeomorph.refl ℂ
  let VE : PoleFreeDomain q → Set ℂ := fun z =>
    if hz : z ∈ C then V ⟨z, hz⟩ ∩ A z else univ
  refine ⟨χE, VE, ?_⟩
  intro c hc
  change c ∈ C at hc
  dsimp only [χE, VE]
  simp only [dif_pos hc]
  refine ⟨(NLARationalCircleMonodromy.actual_fiber_local_power_charts p q hdeg t ⟨c, hc⟩).1,
    (hOpen ⟨c, hc⟩).inter (hA c hc), ⟨hMem ⟨c, hc⟩, hCenter c hc⟩,
    (inter_subset_left.trans (hSource ⟨c, hc⟩)), inter_subset_right,
    (fun z hz => hPole ⟨c, hc⟩ z hz.1), hZero ⟨c, hc⟩,
    (hAnalytic ⟨c, hc⟩).mono inter_subset_left, hDerivative ⟨c, hc⟩,
    (fun z hz => hPower ⟨c, hc⟩ z hz.1)⟩

/-- The only geometric application data are the actual target-domain
homeomorphism and prescribed open neighborhoods of the actual center points.
All polynomial orders, power charts, properness, covers, connectedness and
every-target fiber cardinalities are derived. -/
theorem exists_actual_transported_blocks (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (Z : Set ℂ) (hZ : IsOpen Z) (τ : Z ≃ₜ ℂ) (t : Z)
    (A : PoleFreeDomain q → Set ℂ)
    (hA : ∀ c ∈ rationalMap p q ⁻¹' {t.val}, IsOpen (A c))
    (hCenter : ∀ c ∈ rationalMap p q ⁻¹' {t.val}, c.val ∈ A c) :
    ∃ χ V, rationalChartData p q t.val A χ V ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ c : rationalMap p q ⁻¹' {t.val},
        IsClopen (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        IsCoveringMap (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        PathConnectedSpace (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        (∀ y : transportedPuncturedBall τ t r,
          Nonempty (PowerFiber ((fiberPolynomial p q t.val).rootMultiplicity c.val.val) ≃
            sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
              (rationalCell p q t.val V c.val) ⁻¹' {y})) ∧
        ∀ y : transportedPuncturedBall τ t r,
          Nat.card (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
            (rationalCell p q t.val V c.val) ⁻¹' {y}) =
              (fiberPolynomial p q t.val).rootMultiplicity c.val.val := by
  classical
  obtain ⟨χ, V, hData⟩ := exists_actual_power_charts_within p q hdeg t.val A hA hCenter
  obtain ⟨R, hR, hp⟩ := NLARationalCircleMonodromy.exists_punctured_ball_covering p q hq hdeg hcop t.val
  let C : Set (PoleFreeDomain q) := rationalMap p q ⁻¹' {t.val}
  let n : PoleFreeDomain q → ℕ := fun z => (fiberPolynomial p q t.val).rootMultiplicity z.val
  let embed : PoleFreeDomain q ↪ ℂ := ⟨Subtype.val, Subtype.coe_injective⟩
  have hEmbed : IsOpenEmbedding embed := (poleFreeDomain_open q).isOpenEmbedding_subtypeVal
  have hn : ∀ c ∈ C, n c ≠ 0 := by
    intro c hc
    exact Nat.one_le_iff_ne_zero.mp (hData c hc).1
  have hV : ∀ c ∈ C, IsOpen (V c) := fun c hc => (hData c hc).2.1
  have hMem : ∀ c ∈ C, embed c ∈ V c := by
    intro c hc
    change c.val ∈ V c
    exact (hData c hc).2.2.1
  have hSource : ∀ c ∈ C, V c ⊆ (χ c).source := fun c hc => (hData c hc).2.2.2.1
  have hZero : ∀ c ∈ C, χ c (embed c) = 0 := by
    intro c hc
    change χ c c.val = 0
    rcases hData c hc with ⟨_, _, _, _, _, _, h, _, _, _⟩
    exact h
  have hPower : ∀ c ∈ C, ∀ z ∈ V c, (χ c z) ^ n c = rationalValue p q z - t.val := by
    intro c hc
    rcases hData c hc with ⟨_, _, _, _, _, _, _, _, _, h⟩
    exact h
  obtain ⟨r₀, hr₀, hBlocks⟩ := NLATransportedSheetBlocks.exists_connected_transported_sheet_neighborhoods
    embed hEmbed (rationalMap p q) (rationalMap_isProperMap p q hq hdeg hcop)
    (rationalMap_continuous p q) (rationalMap_finite_fibers p q hdeg)
    (rationalValue p q) (fun _ => rfl) Z hZ τ t R hR hp C
    (rationalMap_finite_fibers p q hdeg t.val) rfl χ n V hn hV hMem hSource hZero hPower
  exact ⟨χ, V, hData, r₀, hr₀, hBlocks⟩

end NLARationalTransportedBlocks

end

/-! Derived exact disjoint exhaustive actual rational sheet partition in transported target neighborhoods. -/

noncomputable section

namespace NLARationalTransportedPartition

open Set Topology Polynomial NLAProperRationalMap NLARationalCover
open NLAPowerMapMonodromy NLALocalSheetBlocks NLAHomeomorphicNeighborhoods
open NLARationalTransportedBlocks

theorem exists_transported_finite_chart_exhaustion {E : Type*} [MetricSpace E]
    (f : E → ℂ) (hf : IsProperMap f)
    {Z : Set ℂ} (τ : Z ≃ₜ ℂ) (t : Z)
    (C : Set E) (hC : C.Finite) (hFiber : f ⁻¹' {t.val} = C)
    (U : E → Set E) (hU : ∀ c ∈ C, IsOpen (U c)) (hCenter : ∀ c ∈ C, c ∈ U c) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r ≤ r₀ → ∀ z : E,
      f z ∈ transportedPuncturedBall τ t r →
        ∃! c : C, z ∈ NLAProperFiberCharts.disjointChart C U c.val := by
  obtain ⟨W, hW, ht, hExhaust⟩ := NLAProperFiberCharts.properMap_finite_chart_exhaustion
    f hf t.val C hC hFiber U hU hCenter
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ht)
  obtain ⟨r₀, hr₀, hOuter⟩ := exists_outer_radius τ t ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hrr z hz
  exact hExhaust z (hBall (hOuter r hrr hz).1)

theorem rational_cells_pairwise_disjoint (p q : Polynomial ℂ) (t : ℂ)
    (V : PoleFreeDomain q → Set ℂ)
    (c d : rationalMap p q ⁻¹' {t}) (hcd : c ≠ d) :
    Disjoint (rationalCell p q t V c.val) (rationalCell p q t V d.val) :=
  NLAProperFiberCharts.disjointChart_pairwise_disjoint _ _ c.val d.val
    c.property d.property (fun h => hcd (Subtype.ext h))

theorem rational_cell_subset_prescribed (p q : Polynomial ℂ) (t : ℂ)
    (A : PoleFreeDomain q → Set ℂ)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ)
    (hData : rationalChartData p q t A χ V) (c : PoleFreeDomain q)
    (hc : c ∈ rationalMap p q ⁻¹' {t}) :
    rationalCell p q t V c ⊆ Subtype.val ⁻¹' A c := by
  intro z hz
  exact (hData c hc).2.2.2.2.1 (NLAProperFiberCharts.disjointChart_subset _ _ _ hz)

/-- All partition and local-block data consumed by the actual chart-charge
assembly are derived from the polynomial pair and actual target homeomorphism.
The cells and every radius are the same in all conjuncts. -/
theorem exists_actual_transported_partition (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (Z : Set ℂ) (hZ : IsOpen Z) (τ : Z ≃ₜ ℂ) (t : Z)
    (A : PoleFreeDomain q → Set ℂ)
    (hA : ∀ c ∈ rationalMap p q ⁻¹' {t.val}, IsOpen (A c))
    (hCenter : ∀ c ∈ rationalMap p q ⁻¹' {t.val}, c.val ∈ A c) :
    ∃ χ V, rationalChartData p q t.val A χ V ∧
      (∀ c ∈ rationalMap p q ⁻¹' {t.val}, rationalCell p q t.val V c ⊆ Subtype.val ⁻¹' A c) ∧
      (∀ c d : rationalMap p q ⁻¹' {t.val}, c ≠ d →
        Disjoint (rationalCell p q t.val V c.val) (rationalCell p q t.val V d.val)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∀ z : PoleFreeDomain q, rationalMap p q z ∈ transportedPuncturedBall τ t r →
          ∃! c : rationalMap p q ⁻¹' {t.val}, z ∈ rationalCell p q t.val V c.val) ∧
        ∀ c : rationalMap p q ⁻¹' {t.val},
        IsClopen (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        IsCoveringMap (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        PathConnectedSpace (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        (∀ y : transportedPuncturedBall τ t r,
          Nonempty (PowerFiber ((fiberPolynomial p q t.val).rootMultiplicity c.val.val) ≃
            sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
              (rationalCell p q t.val V c.val) ⁻¹' {y})) ∧
        ∀ y : transportedPuncturedBall τ t r,
          Nat.card (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
            (rationalCell p q t.val V c.val) ⁻¹' {y}) =
              (fiberPolynomial p q t.val).rootMultiplicity c.val.val := by
  obtain ⟨χ, V, hData, r₁, hr₁, hBlocks⟩ :=
    exists_actual_transported_blocks p q hq hdeg hcop Z hZ τ t A hA hCenter
  have hU : ∀ c ∈ rationalMap p q ⁻¹' {t.val},
      IsOpen ((Subtype.val : PoleFreeDomain q → ℂ) ⁻¹' V c) :=
    fun c hc => (hData c hc).2.1.preimage continuous_subtype_val
  have hCenters : ∀ c ∈ rationalMap p q ⁻¹' {t.val}, c ∈ Subtype.val ⁻¹' V c :=
    fun c hc => (hData c hc).2.2.1
  obtain ⟨r₂, hr₂, hExhaust⟩ := exists_transported_finite_chart_exhaustion
    (rationalMap p q) (rationalMap_isProperMap p q hq hdeg hcop) τ t
    (rationalMap p q ⁻¹' {t.val}) (rationalMap_finite_fibers p q hdeg t.val) rfl
    (fun c => Subtype.val ⁻¹' V c) hU hCenters
  refine ⟨χ, V, hData, rational_cell_subset_prescribed p q t.val A χ V hData,
    rational_cells_pairwise_disjoint p q t.val V,
    min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro r hr hrr
  exact ⟨hExhaust r (hrr.trans (min_le_right _ _)),
    hBlocks r hr (hrr.trans (min_le_left _ _))⟩

end NLARationalTransportedPartition

end

/-! Canonical actual disk-component neighborhoods and derived component labels for every rational sheet cell. -/

noncomputable section

namespace NLARationalComponentCells

open Set Topology Polynomial NLAProperRationalMap NLARationalCover NLAComponentMonodromy
open NLAPowerMapMonodromy NLALocalSheetBlocks NLAHomeomorphicNeighborhoods
open NLARationalTransportedBlocks NLARationalTransportedPartition

def centerInDisk (p q : Polynomial ℂ) (R : ℝ) (t : Metric.ball (0 : ℂ) R)
    (c : rationalMap p q ⁻¹' {t.val}) : diskPreimage p q R :=
  ⟨c.val, by change rationalMap p q c.val ∈ Metric.ball 0 R; rw [show rationalMap p q c.val = t.val from c.property]; exact t.property⟩

def centerComponent (p q : Polynomial ℂ) (R : ℝ) (t : Metric.ball (0 : ℂ) R)
    (c : rationalMap p q ⁻¹' {t.val}) : ConnectedComponents (diskPreimage p q R) :=
  ConnectedComponents.mk (centerInDisk p q R t c)

def centerNeighborhood (p q : Polynomial ℂ) (R : ℝ) (t : Metric.ball (0 : ℂ) R)
    (c : PoleFreeDomain q) : Set ℂ := by
  classical
  exact if hc : c ∈ rationalMap p q ⁻¹' {t.val} then
    planeComponent p q R (centerInDisk p q R t ⟨c, hc⟩) else univ

theorem centerNeighborhood_open (p q : Polynomial ℂ) (R : ℝ) (t : Metric.ball (0 : ℂ) R)
    (c : PoleFreeDomain q) (hc : c ∈ rationalMap p q ⁻¹' {t.val}) :
    IsOpen (centerNeighborhood p q R t c) := by
  classical
  simp only [centerNeighborhood, dif_pos hc]
  exact planeComponent_open p q R (centerInDisk p q R t ⟨c, hc⟩)

theorem centerNeighborhood_mem (p q : Polynomial ℂ) (R : ℝ) (t : Metric.ball (0 : ℂ) R)
    (c : PoleFreeDomain q) (hc : c ∈ rationalMap p q ⁻¹' {t.val}) :
    c.val ∈ centerNeighborhood p q R t c := by
  classical
  simp only [centerNeighborhood, dif_pos hc]
  exact ⟨centerInDisk p q R t ⟨c, hc⟩, mem_connectedComponent, rfl⟩

/-- Membership of an actual constructed cell determines the actual connected
component quotient label of its underlying point, not a chosen label. -/
theorem rational_cell_component_assignment (p q : Polynomial ℂ) (R : ℝ)
    (t : Metric.ball (0 : ℂ) R)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ)
    (hData : rationalChartData p q t.val (centerNeighborhood p q R t) χ V)
    (c : rationalMap p q ⁻¹' {t.val}) (z : PoleFreeDomain q)
    (hz : z ∈ rationalCell p q t.val V c.val) :
    ∃ hzDisk : rationalMap p q z ∈ Metric.ball (0 : ℂ) R,
      ConnectedComponents.mk (⟨z, hzDisk⟩ : diskPreimage p q R) = centerComponent p q R t c := by
  classical
  have hzA := rational_cell_subset_prescribed p q t.val (centerNeighborhood p q R t)
    χ V hData c.val c.property hz
  change z.val ∈ centerNeighborhood p q R t c.val at hzA
  simp only [centerNeighborhood, dif_pos c.property] at hzA
  obtain ⟨d, hd, hdz⟩ := hzA
  have hdE : d.val = z := Subtype.ext hdz
  have hzDisk : rationalMap p q z ∈ Metric.ball (0 : ℂ) R := by rw [← hdE]; exact d.property
  refine ⟨hzDisk, ?_⟩
  have hdEq : d = (⟨z, hzDisk⟩ : diskPreimage p q R) := Subtype.ext hdE
  apply ConnectedComponents.coe_eq_coe'.mpr
  exact hdEq ▸ hd

/-- Complete polynomial-facing partition with canonical actual component
neighborhoods and actual connected-component quotient labels. There are no
prescribed neighborhood, component-label or local-block witnesses as inputs. -/
theorem exists_canonical_component_partition (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (t : Metric.ball (0 : ℂ) R) :
    ∃ χ V, rationalChartData p q t.val (centerNeighborhood p q R t) χ V ∧
      (∀ (c : rationalMap p q ⁻¹' {t.val}) (z : PoleFreeDomain q),
        z ∈ rationalCell p q t.val V c.val →
        ∃ hzDisk : rationalMap p q z ∈ Metric.ball (0 : ℂ) R,
          ConnectedComponents.mk (⟨z, hzDisk⟩ : diskPreimage p q R) = centerComponent p q R t c) ∧
      (∀ c d : rationalMap p q ⁻¹' {t.val}, c ≠ d →
        Disjoint (rationalCell p q t.val V c.val) (rationalCell p q t.val V d.val)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∀ z : PoleFreeDomain q, rationalMap p q z ∈ transportedPuncturedBall τ t r →
          ∃! c : rationalMap p q ⁻¹' {t.val}, z ∈ rationalCell p q t.val V c.val) ∧
        ∀ c : rationalMap p q ⁻¹' {t.val},
        IsClopen (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        IsCoveringMap (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        PathConnectedSpace (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        (∀ y : transportedPuncturedBall τ t r,
          Nonempty (PowerFiber ((fiberPolynomial p q t.val).rootMultiplicity c.val.val) ≃
            sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
              (rationalCell p q t.val V c.val) ⁻¹' {y})) ∧
        ∀ y : transportedPuncturedBall τ t r,
          Nat.card (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
            (rationalCell p q t.val V c.val) ⁻¹' {y}) =
              (fiberPolynomial p q t.val).rootMultiplicity c.val.val := by
  obtain ⟨χ, V, hData, _, hDisjoint, r₀, hr₀, hBlocks⟩ :=
    exists_actual_transported_partition p q hq hdeg hcop (Metric.ball (0 : ℂ) R)
      Metric.isOpen_ball τ t (centerNeighborhood p q R t)
      (centerNeighborhood_open p q R t) (centerNeighborhood_mem p q R t)
  exact ⟨χ, V, hData,
    (fun c z hz => rational_cell_component_assignment p q R t χ V hData c z hz),
    hDisjoint, r₀, hr₀, hBlocks⟩

end NLARationalComponentCells

end

/-! Constructed actual degree-one matrix eigenbranch and nearest-gap stationary-resultant collision. -/

noncomputable section

namespace NLAActualDegreeOneBranch

open Set Filter Topology Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLADegreeOneComponent
  NLAProperAnalyticInverse NLAGcdPencilReduction DeterministicSpectralRegularisation
open scoped Topology Matrix.Norms.L2Operator

/-- Actual degree one supplies bijectivity and properness; the analytic inverse
and the exact moving-pencil root identity are constructed from those facts. -/
theorem exists_degree_one_component_inverse (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧ Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R = planeComponent p q R z₀ ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, q.eval (φ t) ≠ 0 ∧ (p - Polynomial.C t * q).eval (φ t) = 0) ∧
      ∀ z ∈ planeComponent p q R z₀, φ (rationalValue p q z) = z := by
  obtain ⟨hBij, hProper⟩ := planeComponent_bijOn_proper_of_degree_one p q hq hdeg hcop R z₀ b₀ hOne
  exact exists_rational_disk_inverse p q (planeComponent p q R z₀) R
    (planeComponent_open p q R z₀) (planeComponent_poleFree p q R z₀) hBij hProper

/-- Every actual old numerator root in this degree-one component is the value
of the constructed inverse at zero. No centered branch is supplied. -/
theorem exists_centered_degree_one_component_inverse (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (z₀ : diskPreimage p q R)
    (b₀ : diskRegularValues p q R) (hOne : Nat.card (componentRegularMap p q R z₀ ⁻¹' {b₀}) = 1)
    (w : ℂ) (hw : w ∈ planeComponent p q R z₀) (hRoot : p.eval w = 0) :
    ∃ φ : ℂ → ℂ, φ 0 = w ∧ AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧
      Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R = planeComponent p q R z₀ ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, q.eval (φ t) ≠ 0 ∧ (p - Polynomial.C t * q).eval (φ t) = 0) ∧
      ∀ z ∈ planeComponent p q R z₀, φ (rationalValue p q z) = z := by
  obtain ⟨φ, ha, hi, hImage, hRoots, hLeft⟩ := exists_degree_one_component_inverse p q hq hdeg hcop R z₀ b₀ hOne
  refine ⟨φ, ?_, ha, hi, hImage, hRoots, hLeft⟩
  simpa only [rationalValue, hRoot, zero_div] using hLeft w hw

theorem matrix_coefficient_ne_zero_of_overlap {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0) :
    rankOnePencilCoefficient B u v ≠ 0 := by
  intro hZero
  apply hOverlap
  apply (rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals hXW hWX hB hSimple u v i).mp
  rw [hZero, Polynomial.eval_zero]

theorem matrix_old_root_moving {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0) :
    (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals i) = 0 := by
  have hRoot : B.charpoly.eval (eigenvals i) = 0 :=
    (isRoot_of_diagonalization_iff B X W eigenvals hWX hB (eigenvals i)).mpr ⟨i, rfl⟩
  have hNotStationary : (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals i) ≠ 0 := by
    intro hStationary
    have hQ := (stationary_root_is_common B.charpoly (rankOnePencilCoefficient B u v)
      B.charpoly_monic.ne_zero (eigenvals i) hStationary).2
    exact hOverlap ((rankOnePencilCoefficient_root_iff_overlap_zero B X W eigenvals
      hXW hWX hB hSimple u v i).mp hQ)
  exact ((original_root_partition B.charpoly (rankOnePencilCoefficient B u v)
    B.charpoly_monic.ne_zero (eigenvals i)).mp hRoot).resolve_left hNotStationary

theorem matrix_reduced_degree_lt {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ)
    (hn : 1 ≤ n) (hQ : rankOnePencilCoefficient B u v ≠ 0) :
    (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).degree <
      (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).degree := by
  apply reduced_degree_lt _ _ B.charpoly_monic.ne_zero hQ
  simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using rankOnePencilCoefficient_natDegree hn B u v

def movingOldRootDiskPoint {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i : Fin n)
    (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0) (R : ℝ) (hR : 0 < R) :
    diskPreimage (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R := by
  have hQ := matrix_coefficient_ne_zero_of_overlap B X W eigenvals hXW hWX hB hSimple u v i hOverlap
  have hRoot := matrix_old_root_moving B X W eigenvals hXW hWX hB hSimple u v i hOverlap
  refine ⟨⟨eigenvals i, moving_root_denominator_ne_zero _ _ hQ _ hRoot⟩, ?_⟩
  change (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals i) /
    (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals i) ∈ Metric.ball (0 : ℂ) R
  simp [hRoot, hR]

def movingZeroBase {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (R : ℝ) (hR : 0 < R) :
    diskRegularValues (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R :=
  ⟨0, by simp [hR], zero_regular_of_separable _ _ (movingNumerator_separable _ _ B.charpoly_monic.ne_zero
    ((charpoly_separable_iff_injective B X W eigenvals hWX hB).mpr hSimple))⟩

/-- Actual regular component-cover degree at zero for the component containing
this moving old eigenvalue. This is a natural-number condition, not a branch witness. -/
def movingComponentDegree {n : ℕ} (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1) (hB : B = X * Matrix.diagonal eigenvals * W)
    (hSimple : Function.Injective eigenvals) (u v : Fin n → ℂ) (i : Fin n)
    (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0) (R : ℝ) (hR : 0 < R) : ℕ :=
  Nat.card (componentRegularMap (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
    (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R
    (movingOldRootDiskPoint B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR) ⁻¹'
      {movingZeroBase B X W eigenvals hWX hB hSimple u v R hR})

/-- An actual centered univalent matrix eigenbranch, constructed from the
actual degree-one condition of its reduced rational component. -/
theorem exists_actual_matrix_degree_one_branch {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hOne : movingComponentDegree B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR = 1) :
    ∃ φ : ℂ → ℂ, φ 0 = eigenvals i ∧ AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧
      Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R =
        planeComponent (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
          (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R
          (movingOldRootDiskPoint B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R,
        (B + t • outerProduct u v).charpoly.IsRoot (φ t) ∧
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (φ t) ≠ 0 ∧
        (movingNumerator B.charpoly (rankOnePencilCoefficient B u v) - Polynomial.C t *
          movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (φ t) = 0 := by
  let f := movingNumerator B.charpoly (rankOnePencilCoefficient B u v)
  let q := movingDenominator B.charpoly (rankOnePencilCoefficient B u v)
  let z₀ := movingOldRootDiskPoint B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR
  let b₀ := movingZeroBase B X W eigenvals hWX hB hSimple u v R hR
  have hQ := matrix_coefficient_ne_zero_of_overlap B X W eigenvals hXW hWX hB hSimple u v i hOverlap
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hw : eigenvals i ∈ planeComponent f q R z₀ := ⟨z₀, mem_connectedComponent, rfl⟩
  obtain ⟨φ, hφ0, ha, hi, hImage, hRoots, hLeft⟩ := exists_centered_degree_one_component_inverse
    f q (movingDenominator_ne_zero _ _ hQ) (matrix_reduced_degree_lt B u v hn hQ)
    (reduced_pair_coprime _ _ hQ) R z₀ b₀ hOne (eigenvals i) hw
    (matrix_old_root_moving B X W eigenvals hXW hWX hB hSimple u v i hOverlap)
  refine ⟨φ, hφ0, ha, hi, hImage, ?_⟩
  intro t ht
  refine ⟨?_, (hRoots t ht).1, (hRoots t ht).2⟩
  change (B + t • outerProduct u v).charpoly.eval (φ t) = 0
  rw [charpoly_rankOne_affine, pencil_factorization B.charpoly (rankOnePencilCoefficient B u v)
    B.charpoly_monic.ne_zero, Polynomial.eval_mul, (hRoots t ht).2, mul_zero]

/-- Source collision at a distinct old eigenvalue. All branch properties are
constructed from the actual degree-one component; the resultant is the actual
stationary factor/resultant of the matrix rank-one pencil. -/
theorem actual_degree_one_marked_stationary_resultant {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i j : Fin n) (hji : j ≠ i)
    (hOverlap : projectorOverlap (basisProjector X W i) u v ≠ 0) (R : ℝ) (hR : 0 < R)
    (hOne : movingComponentDegree B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR = 1)
    (hMarked : 4 * ‖eigenvals j - eigenvals i‖ < R * ‖projectorOverlap (basisProjector X W i) u v‖) :
    ∃ (φ : ℂ → ℂ) (t : ℂ), φ 0 = eigenvals i ∧ AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧
      Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R =
        planeComponent (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
          (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R
          (movingOldRootDiskPoint B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR) ∧
      ‖t‖ < R ∧ t ≠ 0 ∧ φ t = eigenvals j ∧
      (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) = 0 ∧
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) ≠ 0 ∧
      rationalValue (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) (eigenvals j) = t ∧
      (NLADiscriminantProduct.stationaryResultantPolynomial
        (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v))
        (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v))).eval t = 0 := by
  obtain ⟨φ, hφ0, ha, hi, hImage, hRoots⟩ := exists_actual_matrix_degree_one_branch
    B X W eigenvals hXW hWX hB hSimple u v i hOverlap R hR hOne
  obtain ⟨t, ht, hAt, hResultant⟩ := NLAMovingEigenbranch.marked_univalent_branch_stationary_resultant
    B X W eigenvals hXW hWX hB hSimple u v i j hji φ R hR hφ0 ha hi (fun s hs => (hRoots s hs).1) hMarked
  have htBall : t ∈ Metric.ball (0 : ℂ) R := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hMoving := (hRoots t htBall).2
  rw [hAt] at hMoving
  have hT0 : t ≠ 0 := by
    intro hz
    have he : eigenvals j = eigenvals i := by
      calc eigenvals j = φ t := hAt.symm
           _ = φ 0 := by rw [hz]
           _ = eigenvals i := hφ0
    exact hji (hSimple he)
  have hNotMoving : (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) ≠ 0 := by
    intro hf
    have hProd : t * (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) = 0 := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hf, zero_sub, neg_eq_zero] using hMoving.2
    exact hT0 ((mul_eq_zero.mp hProd).resolve_right hMoving.1)
  have hOldRoot : B.charpoly.eval (eigenvals j) = 0 :=
    (isRoot_of_diagonalization_iff B X W eigenvals hWX hB (eigenvals j)).mpr ⟨j, rfl⟩
  have hStationary := ((original_root_partition B.charpoly (rankOnePencilCoefficient B u v)
    B.charpoly_monic.ne_zero (eigenvals j)).mp hOldRoot).resolve_right hNotMoving
  have hValue : rationalValue (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) (eigenvals j) = t := by
    change (movingNumerator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) /
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) = t
    apply (div_eq_iff hMoving.1).mpr
    have h := hMoving.2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  exact ⟨φ, t, hφ0, ha, hi, hImage, ht, hT0, hAt, hStationary, hMoving.1, hValue, hResultant⟩

/-- The strict source marking condition itself excludes a zero overlap. -/
theorem overlap_ne_zero_of_gap_marked {n : ℕ} (hn : 2 ≤ n) (X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (r : ℝ)
    (hMarked : 4 * NLASpectralBounds.nearestGap eigenvals i <
      r * ‖projectorOverlap (basisProjector X W i) u v‖) :
    projectorOverlap (basisProjector X W i) u v ≠ 0 := by
  have hGap := (NLASpectralBounds.nearestGap_positive_attained_minimum eigenvals
    hSimple i (NLASpectralBounds.fin_has_other_index hn i)).1
  intro hZero
  rw [hZero, norm_zero, mul_zero] at hMarked
  linarith

/-- Source marked degree-one collision. The nearest distinct old eigenvalue,
analytic univalent inverse, and actual stationary-resultant zero are all
constructed. The strict r < R < 2r choice and strict marking are retained. -/
theorem source_marked_degree_one_stationary_collision {n : ℕ} (hn : 2 ≤ n)
    (B X W : CMatrix n) (eigenvals : Fin n → ℂ)
    (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hSimple : Function.Injective eigenvals)
    (u v : Fin n → ℂ) (i : Fin n) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r)
    (hMarked : 4 * NLASpectralBounds.nearestGap eigenvals i <
      r * ‖projectorOverlap (basisProjector X W i) u v‖)
    (hOne : movingComponentDegree B X W eigenvals hXW hWX hB hSimple u v i
      (overlap_ne_zero_of_gap_marked hn X W eigenvals hSimple u v i r hMarked)
      R (hr.trans hrR) = 1) :
    ∃ (j : Fin n) (φ : ℂ → ℂ) (t : ℂ), j ≠ i ∧
      NLASpectralBounds.nearestGap eigenvals i = ‖eigenvals i - eigenvals j‖ ∧
      (∀ k : Fin n, k ≠ i → ‖eigenvals i - eigenvals j‖ ≤ ‖eigenvals i - eigenvals k‖) ∧
      φ 0 = eigenvals i ∧ AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R) ∧
      Set.InjOn φ (Metric.ball (0 : ℂ) R) ∧
      φ '' Metric.ball (0 : ℂ) R =
        planeComponent (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
          (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) R
          (movingOldRootDiskPoint B X W eigenvals hXW hWX hB hSimple u v i
            (overlap_ne_zero_of_gap_marked hn X W eigenvals hSimple u v i r hMarked) R (hr.trans hrR)) ∧
      ‖t‖ < R ∧ ‖t‖ < 2 * r ∧ t ≠ 0 ∧ φ t = eigenvals j ∧
      (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) = 0 ∧
      (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)).eval (eigenvals j) ≠ 0 ∧
      rationalValue (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v)) (eigenvals j) = t ∧
      (NLADiscriminantProduct.stationaryResultantPolynomial
        (stationaryFactor B.charpoly (rankOnePencilCoefficient B u v))
        (movingNumerator B.charpoly (rankOnePencilCoefficient B u v))
        (movingDenominator B.charpoly (rankOnePencilCoefficient B u v))).eval t = 0 := by
  obtain ⟨hGap, ⟨j, hji, hGapEq⟩, hMin⟩ :=
    NLASpectralBounds.nearestGap_positive_attained_minimum eigenvals hSimple i
      (NLASpectralBounds.fin_has_other_index hn i)
  have hAtR : 4 * ‖eigenvals j - eigenvals i‖ <
      R * ‖projectorOverlap (basisProjector X W i) u v‖ := by
    rw [norm_sub_rev, ← hGapEq]
    exact hMarked.trans_le (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _))
  obtain ⟨φ, t, hφ0, ha, hi, hImage, ht, hT0, hAt, hStationary, hDenom, hValue, hResultant⟩ :=
    actual_degree_one_marked_stationary_resultant B X W eigenvals hXW hWX hB hSimple
      u v i j hji (overlap_ne_zero_of_gap_marked hn X W eigenvals hSimple u v i r hMarked)
      R (hr.trans hrR) hOne hAtR
  refine ⟨j, φ, t, hji, hGapEq, ?_, hφ0, ha, hi, hImage, ht, ht.trans hRr, hT0,
    hAt, hStationary, hDenom, hValue, hResultant⟩
  intro k hki
  rw [← hGapEq]
  exact hMin k hki

end NLAActualDegreeOneBranch

end

/-! Exact arbitrary invariant-partition cycle charge and summed component ramification bounds. -/

noncomputable section

namespace NLAArbitraryBlockCharge

open Set Equiv NLAEquivariantCycles
open scoped BigOperators Classical

theorem embedded_local_factor_mem {α β : Type*} [Fintype α] [Fintype β]
    (σ : Perm α) (τ : Perm β) (L : α ↪ β)
    (hComm : ∀ a, τ (L a) = L (σ a)) (c : Perm α) (hc : c ∈ σ.cycleFactorsFinset) :
    c.viaEmbedding L ∈ τ.cycleFactorsFinset := by
  classical
  obtain ⟨hCycle, hAgree⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  apply Perm.mem_cycleFactorsFinset_iff.mpr
  refine ⟨viaEmbedding_isCycle c L hCycle, ?_⟩
  intro b hb
  rw [viaEmbedding_support] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  rw [Perm.viaEmbedding_apply, hComm]
  exact congrArg L (hAgree a ha)

theorem global_factor_from_local_factor {ι β : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b, ∃ i a, L i a = b) (c : Perm β) (hc : c ∈ τ.cycleFactorsFinset) :
    ∃ i d, d ∈ (σ i).cycleFactorsFinset ∧ c = d.viaEmbedding (L i) := by
  classical
  obtain ⟨b, hb⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  obtain ⟨i, a, rfl⟩ := hCover b
  have hMoved : τ (L i a) ≠ L i a := by
    intro hFix
    exact (Perm.mem_support.mp hb) (((Perm.mem_cycleFactorsFinset_iff.mp hc).2 _ hb).trans hFix)
  have hLocalMoved : σ i a ≠ a := by
    intro hFix
    exact hMoved ((hComm i a).trans (congrArg (L i) hFix))
  let d := (σ i).cycleOf a
  have hd : d ∈ (σ i).cycleFactorsFinset :=
    Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hLocalMoved)
  have hFactor := embedded_local_factor_mem (σ i) τ (L i) (hComm i) d hd
  have hbBlock : L i a ∈ (d.viaEmbedding (L i)).support := by
    rw [Perm.mem_support, Perm.viaEmbedding_apply]
    intro he
    exact hLocalMoved (by simpa only [d, Perm.cycleOf_apply_self] using (L i).injective he)
  refine ⟨i, d, hd, ?_⟩
  exact ((Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff τ c hc (L i a)).mpr hb).trans
    (((Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff τ _ hFactor (L i a)).mpr hbBlock).symm)

theorem embedded_factors_sigma_injective {ι β : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (L : ∀ i, A i ↪ β)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    Set.InjOn (fun x : Σ i, Perm (A i) => x.2.viaEmbedding (L x.1))
      {x | x.2 ∈ (σ x.1).cycleFactorsFinset} := by
  classical
  rintro ⟨i, c⟩ hc ⟨j, d⟩ hd he
  change c ∈ (σ i).cycleFactorsFinset at hc
  change d ∈ (σ j).cycleFactorsFinset at hd
  change c.viaEmbedding (L i) = d.viaEmbedding (L j) at he
  have hij : i = j := by
    by_contra hne
    obtain ⟨b, hb⟩ := (viaEmbedding_isCycle c (L i)
      (Perm.mem_cycleFactorsFinset_iff.mp hc).1).nonempty_support
    have hb' : b ∈ (d.viaEmbedding (L j)).support := by rw [← he]; exact hb
    exact Set.disjoint_left.mp (hDisjoint i j hne)
      (viaEmbedding_support_subset_range c (L i) b hb)
      (viaEmbedding_support_subset_range d (L j) b hb')
  subst j
  have hcd : c = d := Perm.viaEmbeddingHom_injective (L i) he
  exact congrArg (Sigma.mk i) hcd

/-- Every actual global cycle factor belongs to exactly one block, even when
the block permutation has many cycles or is the identity. -/
theorem cycleFactors_arbitrary_blocks {ι β : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b, ∃ i a, L i a = b) :
    τ.cycleFactorsFinset =
      (Finset.univ.sigma (fun i => (σ i).cycleFactorsFinset)).image
        (fun x : Σ i, Perm (A i) => x.2.viaEmbedding (L x.1)) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨i, d, hd, rfl⟩ := global_factor_from_local_factor σ τ L hComm hCover c hc
    exact Finset.mem_image.mpr ⟨⟨i, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hd⟩, rfl⟩
  · intro hc
    obtain ⟨⟨i, d⟩, hd, rfl⟩ := Finset.mem_image.mp hc
    exact embedded_local_factor_mem (σ i) τ (L i) (hComm i) d (Finset.mem_sigma.mp hd).2

theorem cycleCharge_arbitrary_exhaustive_blocks {ι β : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [Fintype β]
    (σ : ∀ i, Perm (A i)) (τ : Perm β) (L : ∀ i, A i ↪ β)
    (hComm : ∀ i a, τ (L i a) = L i (σ i a))
    (hCover : ∀ b, ∃ i a, L i a = b)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (range (L i)) (range (L j))) :
    cycleCharge τ = ∑ i, cycleCharge (σ i) := by
  classical
  rw [cycleCharge, cycleFactors_arbitrary_blocks σ τ L hComm hCover, Finset.sum_image]
  · rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i hi
    unfold cycleCharge
    apply Finset.sum_congr rfl
    intro c hc
    rw [viaEmbedding_support_card]
  · intro x hx y hy he
    exact embedded_factors_sigma_injective σ L hDisjoint
      (Finset.mem_sigma.mp hx).2 (Finset.mem_sigma.mp hy).2 he

def restrictedPermutation {A : Type*} (g : Perm A) (K : Set A)
    (hInv : ∀ a, g a ∈ K ↔ a ∈ K) : Perm K := g.subtypePerm hInv

theorem cycleCharge_eq_ramificationCost {A : Type*} [Fintype A] [DecidableEq A]
    (g : Perm A) : cycleCharge g = NLAMonodromyCount.ramificationCost g := by
  classical
  have hd : (inferInstance : DecidableEq A) = Classical.decEq A := Subsingleton.elim _ _
  cases hd
  rfl

/-- The local actions and all intertwining equations are derived from the
actual invariant subsets, rather than supplied as local permutation data. -/
theorem cycleCharge_invariant_partition {ι A : Type*} [Fintype ι] [Fintype A]
    (g : Perm A) (K : ι → Set A) (hInv : ∀ c a, g a ∈ K c ↔ a ∈ K c)
    (hCover : ∀ a, ∃ c, a ∈ K c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (K c) (K d)) :
    cycleCharge g = ∑ c, cycleCharge (restrictedPermutation g (K c) (hInv c)) := by
  classical
  let L : ∀ c, K c ↪ A := fun _ => ⟨Subtype.val, Subtype.val_injective⟩
  apply cycleCharge_arbitrary_exhaustive_blocks
    (fun c => restrictedPermutation g (K c) (hInv c)) g L (fun _ _ => rfl)
  · intro a
    obtain ⟨c, hc⟩ := hCover a
    exact ⟨c, ⟨a, hc⟩, rfl⟩
  · intro c d hcd
    apply Set.disjoint_left.mpr
    rintro a ⟨x, rfl⟩ ⟨y, hy⟩
    change y.val = x.val at hy
    exact (Set.disjoint_left.mp (hDisjoint c d hcd)) x.property (hy ▸ y.property)

/-- Sum the transitive-group lower bounds over the actual invariant component
partition. Exact charge additivity prevents charging any generator twice. -/
theorem sum_component_card_sub_one_le_generator_charge
    {ι ν A : Type*} [Fintype ι] [Fintype ν] [Fintype A]
    (g : ν → Perm A) (K : ι → Set A) [∀ c, Nonempty (K c)]
    (hInv : ∀ k c a, g k a ∈ K c ↔ a ∈ K c)
    (hCover : ∀ a, ∃ c, a ∈ K c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (K c) (K d))
    (hTrans : ∀ c, ∀ x y : K c,
      ∃ σ ∈ Subgroup.closure (range (fun k => restrictedPermutation (g k) (K c) (hInv k c))),
        σ x = y) :
    (∑ c, (Nat.card (K c) - 1)) ≤ ∑ k, cycleCharge (g k) := by
  classical
  calc
    (∑ c, (Nat.card (K c) - 1)) ≤
        ∑ c, ∑ k, cycleCharge (restrictedPermutation (g k) (K c) (hInv k c)) := by
      apply Finset.sum_le_sum
      intro c hc
      have h := NLAMonodromyCount.card_sub_one_le_ramificationCost
        (fun k => restrictedPermutation (g k) (K c) (hInv k c)) (hTrans c)
      simpa only [Nat.card_eq_fintype_card, ← cycleCharge_eq_ramificationCost] using h
    _ = ∑ k, ∑ c, cycleCharge (restrictedPermutation (g k) (K c) (hInv k c)) := Finset.sum_comm
    _ = ∑ k, cycleCharge (g k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (cycleCharge_invariant_partition (g k) K (hInv k) hCover hDisjoint).symm

theorem sum_large_component_cards_le_twice_generator_charge
    {ι ν A : Type*} [Fintype ι] [Fintype ν] [Fintype A]
    (g : ν → Perm A) (K : ι → Set A) [∀ c, Nonempty (K c)]
    (hInv : ∀ k c a, g k a ∈ K c ↔ a ∈ K c)
    (hCover : ∀ a, ∃ c, a ∈ K c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (K c) (K d))
    (hTrans : ∀ c, ∀ x y : K c,
      ∃ σ ∈ Subgroup.closure (range (fun k => restrictedPermutation (g k) (K c) (hInv k c))),
        σ x = y) :
    (∑ c, if 2 ≤ Nat.card (K c) then Nat.card (K c) else 0) ≤
      2 * ∑ k, cycleCharge (g k) := by
  classical
  have hCards : (∑ c, if 2 ≤ Nat.card (K c) then Nat.card (K c) else 0) ≤
      2 * ∑ c, (Nat.card (K c) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    split_ifs with h
    · omega
    · exact Nat.zero_le _
  exact hCards.trans (Nat.mul_le_mul_left 2
    (sum_component_card_sub_one_le_generator_charge g K hInv hCover hDisjoint hTrans))

end NLAArbitraryBlockCharge

end

/-! Derived actual restricted generator words and restricted transitivity from ambient generated orbits. -/

noncomputable section

namespace NLARestrictedGeneratorOrbit

open Set Equiv NLAArbitraryBlockCharge

theorem generated_word_intertwining {ν A B : Type*}
    (g : ν → Perm A) (p : ν → Perm B) (L : B ↪ A)
    (hComm : ∀ k b, g k (L b) = L (p k b)) :
    ∀ h ∈ Subgroup.closure (range g),
      ∃ σ ∈ Subgroup.closure (range p), ∀ b, h (L b) = L (σ b) := by
  let P := Subgroup.closure (range p)
  let H : Subgroup (Perm A) :=
    { carrier := {h | ∃ σ ∈ P, ∀ b, h (L b) = L (σ b)}
      one_mem' := ⟨1, P.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro h₁ h₂ ⟨σ, hσ, eσ⟩ ⟨τ, hτ, eτ⟩
        refine ⟨σ * τ, P.mul_mem hσ hτ, ?_⟩
        intro b
        change h₁ (h₂ (L b)) = L (σ (τ b))
        rw [eτ, eσ]
      inv_mem' := by
        rintro h ⟨σ, hσ, eh⟩
        refine ⟨σ⁻¹, P.inv_mem hσ, ?_⟩
        intro b
        apply h.injective
        change h (h⁻¹ (L b)) = h (L (σ⁻¹ b))
        rw [Perm.inv_def, Equiv.apply_symm_apply, eh, Perm.inv_def, Equiv.apply_symm_apply] }
  have hClosure : Subgroup.closure (range g) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro h ⟨k, rfl⟩
    exact ⟨p k, Subgroup.subset_closure ⟨k, rfl⟩, hComm k⟩
  intro h hh
  exact hClosure hh

theorem generated_transitivity_of_intertwining_embedding {ν A B : Type*}
    (g : ν → Perm A) (p : ν → Perm B) (L : B ↪ A)
    (hComm : ∀ k b, g k (L b) = L (p k b))
    (hOrbit : ∀ x y : B, ∃ h ∈ Subgroup.closure (range g), h (L x) = L y) :
    ∀ x y : B, ∃ σ ∈ Subgroup.closure (range p), σ x = y := by
  intro x y
  obtain ⟨h, hh, hxy⟩ := hOrbit x y
  obtain ⟨σ, hσ, eσ⟩ := generated_word_intertwining g p L hComm h hh
  exact ⟨σ, hσ, L.injective ((eσ x).symm.trans hxy)⟩

/-- The actions on the invariant subset are the actual subtype restrictions;
ambient PointOrbit conclusions therefore imply transitivity of their actual
generated subgroup without a supplied word or restriction homomorphism. -/
theorem restricted_generators_transitive_of_ambient_orbits {ν A : Type*}
    (g : ν → Perm A) (K : Set A)
    (hInv : ∀ k a, g k a ∈ K ↔ a ∈ K)
    (hOrbit : ∀ x y : K, ∃ h ∈ Subgroup.closure (range g), h x.val = y.val) :
    ∀ x y : K,
      ∃ σ ∈ Subgroup.closure (range (fun k => restrictedPermutation (g k) K (hInv k))),
        σ x = y := by
  exact generated_transitivity_of_intertwining_embedding g
    (fun k => restrictedPermutation (g k) K (hInv k))
    ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ => rfl) hOrbit

end NLARestrictedGeneratorOrbit

end

/-! Actual chart geometry and connected clopen component partition derive summed component charge bounds. -/

noncomputable section

namespace NLAActualAtlasChargeBound

open Set Function Equiv
open NLACoverTransition NLACoverTransition.CoverChart NLACoverChartGluing
open NLAClopenOrbitGluing NLAClopenBlockLift NLAArbitraryBlockCharge
open NLARestrictedGeneratorOrbit NLAEquivariantCycles
open scoped BigOperators Classical

variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [DiscreteTopology A]
variable {f : E → X} {U : Set X}

def chartBlockLabels (χ : CoverChart f U A) (x₀ : U) (S : Set E) : Set A :=
  {i | χ.point i x₀ ∈ S}

omit [DiscreteTopology A] in
theorem chart_point_clopen_membership [PreconnectedSpace U]
    (χ : CoverChart f U A) (S : Set E) (hS : IsClopen S) (x y : U) (i : A) :
    χ.point i x ∈ S ↔ χ.point i y ∈ S := by
  exact continuous_mem_clopen_iff (f := (id : E → E)) (B := univ)
    (χ.point i) (χ.point_continuous i) (fun _ => mem_univ _)
    (hS.preimage continuous_subtype_val) x y

omit [DiscreteTopology A] in
theorem transitionRatio_preserves_global_clopen_block
    [PreconnectedSpace U] {V : Set X} [PreconnectedSpace V]
    {J : Type*} [TopologicalSpace J]
    (χ : CoverChart f U A) (ψ : CoverChart f V J)
    (a b : (U ∩ V : Set X)) (x₀ : U) (S : Set E) (hS : IsClopen S) (i : A) :
    χ.transitionRatio ψ b a i ∈ chartBlockLabels χ x₀ S ↔
      i ∈ chartBlockLabels χ x₀ S := by
  have h₁ := chart_point_clopen_membership χ S hS x₀
    ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).1⟩ i
  have h₂ := chart_point_clopen_membership ψ S hS
    ⟨b.val, ((mem_inter_iff b.val U V).mp b.property).2⟩
    ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).2⟩ (χ.transitionEquiv ψ b i)
  have h₃ := chart_point_clopen_membership χ S hS
    ⟨a.val, ((mem_inter_iff a.val U V).mp a.property).1⟩ x₀ (χ.transitionRatio ψ b a i)
  have hb := χ.transition_point ψ b i
  change ψ.point (χ.transitionEquiv ψ b i) _ = _ at hb
  have ha := χ.transition_point ψ a (χ.transitionRatio ψ b a i)
  have hi : χ.transitionEquiv ψ a (χ.transitionRatio ψ b a i) = χ.transitionEquiv ψ b i := by
    simp only [transitionRatio, Equiv.trans_apply, Equiv.apply_symm_apply]
  change ψ.point (χ.transitionEquiv ψ a (χ.transitionRatio ψ b a i)) _ = _ at ha
  rw [hi] at ha
  rw [hb, ha] at h₂
  exact (h₁.trans (h₂.trans h₃)).symm

def atlasTransitionGenerators {ν : Type*} {J : ν → Type*}
    [∀ k, TopologicalSpace (J k)] (V : ν → Set X)
    (χ : CoverChart f U A) (ψ : ∀ k, CoverChart f (V k) (J k))
    (a b : ∀ k, (U ∩ V k : Set X)) : ν → Perm A :=
  fun k => χ.transitionRatio (ψ k) (b k) (a k)

/-- Pointwise clopen gluing on the actual connected component compares only
its realized labels, not all ambient chart labels. -/
theorem actual_chart_block_ambient_orbits
    {ν : Type*} {J : ν → Type*} [∀ k, TopologicalSpace (J k)]
    [∀ k, DiscreteTopology (J k)]
    (hf : Continuous f) (V : ν → Set X)
    (χ : CoverChart f U A) (ψ : ∀ k, CoverChart f (V k) (J k))
    (a b : ∀ k, (U ∩ V k : Set X)) (x₀ : U)
    (hU : IsOpen U) (hV : ∀ k, IsOpen (V k))
    (hDisjoint : ∀ k l, k ≠ l → Disjoint (V k) (V l))
    (hCover : ∀ z : E, f z ∈ U ∨ ∃ k, f z ∈ V k)
    (hTransition : ∀ k (x : (U ∩ V k : Set X)),
      χ.transitionEquiv (ψ k) x = χ.transitionEquiv (ψ k) (a k) ∨
      χ.transitionEquiv (ψ k) x = χ.transitionEquiv (ψ k) (b k))
    (S : Set E) [PreconnectedSpace S] (i j : A)
    (hi : i ∈ chartBlockLabels χ x₀ S) (hj : j ∈ chartBlockLabels χ x₀ S) :
    ∃ h ∈ Subgroup.closure (range (atlasTransitionGenerators V χ ψ a b)), h i = j := by
  let F : S → X := fun z => f z.val
  let base : S → A := fun z => extendedLabel χ i z.val
  let side : ∀ k, S → J k := fun k z =>
    extendedLabel (ψ k) (χ.transitionEquiv (ψ k) (a k) i) z.val
  let x : S := ⟨χ.point i x₀, hi⟩
  let y : S := ⟨χ.point j x₀, hj⟩
  have hBase : ContinuousOn base (F ⁻¹' U) :=
    (extendedLabel_continuousOn χ i).comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hSide : ∀ k, ContinuousOn (side k) (F ⁻¹' V k) := fun k =>
    (extendedLabel_continuousOn (ψ k) (χ.transitionEquiv (ψ k) (a k) i)).comp
      continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hx : x ∈ F ⁻¹' U := by
    change f (χ.point i x₀) ∈ U
    rw [χ.point_projects]
    exact x₀.property
  have hy : y ∈ F ⁻¹' U := by
    change f (χ.point j x₀) ∈ U
    rw [χ.point_projects]
    exact x₀.property
  have hD : ∀ k l, k ≠ l → Disjoint (F ⁻¹' V k) (F ⁻¹' V l) := by
    intro k l hkl
    exact (hDisjoint k l hkl).preimage F
  have hT : ∀ k z, z ∈ F ⁻¹' U → z ∈ F ⁻¹' V k →
      side k z = χ.transitionEquiv (ψ k) (a k) (base z) ∨
      side k z = χ.transitionEquiv (ψ k) (b k) (base z) := by
    intro k z hzU hzV
    have he := extendedLabel_transition χ (ψ k) i
      (χ.transitionEquiv (ψ k) (a k) i) z.val hzU hzV
    rcases hTransition k ⟨f z.val, hzU, hzV⟩ with hLower | hUpper
    · exact Or.inl (he.trans (congrArg (fun e : A ≃ J k => e (base z)) hLower))
    · exact Or.inr (he.trans (congrArg (fun e : A ≃ J k => e (base z)) hUpper))
  obtain ⟨h, hh⟩ := two_chart_baseLabels_same_orbit
    (F ⁻¹' U) (fun k => F ⁻¹' V k) base side
    (fun k => χ.transitionEquiv (ψ k) (a k)) (fun k => χ.transitionEquiv (ψ k) (b k))
    (fun z => hCover z.val) (hU.preimage (hf.comp continuous_subtype_val))
    (fun k => (hV k).preimage (hf.comp continuous_subtype_val)) hBase hSide hD hT x y hx hy
  refine ⟨h.val, h.property, ?_⟩
  change h.val (base x) = base y at hh
  simpa only [base, x, y, extendedLabel_point] using hh

/-- Both global component bounds follow from the actual atlas and actual
connected clopen component partition. No invariance, generated-transitivity,
restriction-word, or charge equality is supplied. -/
theorem actual_atlas_component_charge_bounds
    {ν ι : Type*} [Fintype ν] [Fintype ι] [Fintype A]
    {J : ν → Type*} [∀ k, TopologicalSpace (J k)] [∀ k, DiscreteTopology (J k)]
    [PreconnectedSpace U]
    (hf : Continuous f) (V : ν → Set X) [∀ k, PreconnectedSpace (V k)]
    (χ : CoverChart f U A) (ψ : ∀ k, CoverChart f (V k) (J k))
    (a b : ∀ k, (U ∩ V k : Set X)) (x₀ : U)
    (hU : IsOpen U) (hV : ∀ k, IsOpen (V k))
    (hPatchDisjoint : ∀ k l, k ≠ l → Disjoint (V k) (V l))
    (hCover : ∀ z : E, f z ∈ U ∨ ∃ k, f z ∈ V k)
    (hTransition : ∀ k (x : (U ∩ V k : Set X)),
      χ.transitionEquiv (ψ k) x = χ.transitionEquiv (ψ k) (a k) ∨
      χ.transitionEquiv (ψ k) x = χ.transitionEquiv (ψ k) (b k))
    (S : ι → Set E) [∀ c, PreconnectedSpace (S c)]
    (hClopen : ∀ c, IsClopen (S c))
    (hExhaust : ∀ z : E, f z = x₀.val → ∃ c, z ∈ S c)
    (hBlockDisjoint : ∀ c d, c ≠ d → Disjoint (S c) (S d))
    (hPositive : ∀ c, ∃ i, i ∈ chartBlockLabels χ x₀ (S c)) :
    (∑ c, (Nat.card (chartBlockLabels χ x₀ (S c)) - 1)) ≤
        ∑ k, cycleCharge (atlasTransitionGenerators V χ ψ a b k) ∧
      (∑ c, if 2 ≤ Nat.card (chartBlockLabels χ x₀ (S c))
        then Nat.card (chartBlockLabels χ x₀ (S c)) else 0) ≤
        2 * ∑ k, cycleCharge (atlasTransitionGenerators V χ ψ a b k) := by
  let g := atlasTransitionGenerators V χ ψ a b
  let K : ι → Set A := fun c => chartBlockLabels χ x₀ (S c)
  let : ∀ c, Nonempty (K c) := fun c => by
    obtain ⟨i, hi⟩ := hPositive c
    exact ⟨⟨i, hi⟩⟩
  have hInv : ∀ k c i, g k i ∈ K c ↔ i ∈ K c := fun k c i =>
    transitionRatio_preserves_global_clopen_block χ (ψ k) (a k) (b k) x₀ (S c) (hClopen c) i
  have hKCover : ∀ i, ∃ c, i ∈ K c := fun i =>
    hExhaust (χ.point i x₀) (χ.point_projects i x₀)
  have hKDisjoint : ∀ c d, c ≠ d → Disjoint (K c) (K d) := fun c d hcd =>
    (hBlockDisjoint c d hcd).preimage (fun i => χ.point i x₀)
  have hTrans : ∀ c, ∀ x y : K c,
      ∃ σ ∈ Subgroup.closure (range (fun k => restrictedPermutation (g k) (K c) (hInv k c))),
        σ x = y := by
    intro c
    apply restricted_generators_transitive_of_ambient_orbits g (K c) (fun k => hInv k c)
    intro x y
    exact actual_chart_block_ambient_orbits hf V χ ψ a b x₀ hU hV hPatchDisjoint hCover
      hTransition (S c) x.val y.val x.property y.property
  exact ⟨sum_component_card_sub_one_le_generator_charge g K hInv hKCover hKDisjoint hTrans,
    sum_large_component_cards_le_twice_generator_charge g K hInv hKCover hKDisjoint hTrans⟩

end NLAActualAtlasChargeBound

end

/-! Actual component-wise stationary captures are distinct and bounded by finite actual stationary target counts. -/

noncomputable section

namespace NLAComponentStationarySelection

open Set Function NLAProperRationalMap NLARationalCover NLAComponentMonodromy

def representative (p q : Polynomial ℂ) (R : ℝ)
    (c : ConnectedComponents (diskPreimage p q R)) : diskPreimage p q R :=
  (ConnectedComponents.surjective_coe c).choose

theorem representative_class (p q : Polynomial ℂ) (R : ℝ)
    (c : ConnectedComponents (diskPreimage p q R)) :
    ConnectedComponents.mk (representative p q R c) = c :=
  (ConnectedComponents.surjective_coe c).choose_spec

def planeClass (p q : Polynomial ℂ) (R : ℝ)
    (c : ConnectedComponents (diskPreimage p q R)) : Set ℂ :=
  planeComponent p q R (representative p q R c)

theorem plane_components_disjoint (p q : Polynomial ℂ) (R : ℝ)
    (a b : diskPreimage p q R) (hab : ConnectedComponents.mk a ≠ ConnectedComponents.mk b) :
    Disjoint (planeComponent p q R a) (planeComponent p q R b) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨x, hx, hxw⟩ ⟨y, hy, hyw⟩
  have hxy : x = y := (diskPlaneInclusion_isOpenEmbedding p q R).injective (hxw.trans hyw.symm)
  subst y
  have hxa := ConnectedComponents.coe_eq_coe'.mpr hx
  have hxb := ConnectedComponents.coe_eq_coe'.mpr hy
  exact hab (hxa.symm.trans hxb)

theorem plane_classes_disjoint (p q : Polynomial ℂ) (R : ℝ)
    (c d : ConnectedComponents (diskPreimage p q R)) (hcd : c ≠ d) :
    Disjoint (planeClass p q R c) (planeClass p q R d) := by
  apply plane_components_disjoint
  simpa only [representative_class] using hcd

/-- Selected captured points in distinct actual components are distinct,
even when their parameter values coincide. -/
theorem selected_points_injective (p q : Polynomial ℂ) (R : ℝ)
    (I : Set (ConnectedComponents (diskPreimage p q R))) (w : I → ℂ)
    (hw : ∀ i, w i ∈ planeClass p q R i.val) : Injective w := by
  intro i j hij
  by_contra hne
  have hClasses : i.val ≠ j.val := fun he => hne (Subtype.ext he)
  exact Set.disjoint_left.mp (plane_classes_disjoint p q R i.val j.val hClasses)
    (hw i) (hij ▸ hw j)

def stationaryTargets (h f q : Polynomial ℂ) (R : ℝ) : Set ℂ :=
  {w | h.eval w = 0 ∧ q.eval w ≠ 0 ∧ ‖rationalValue f q w‖ < R}

theorem stationaryTargets_finite (h f q : Polynomial ℂ) (hh : h ≠ 0) (R : ℝ) :
    (stationaryTargets h f q R).Finite := by
  apply (h.rootSet_finite ℂ).subset
  intro w hw
  exact (Polynomial.mem_rootSet_of_ne hh).mpr hw.1

/-- Actual component-wise stationary captures give a lower bound on the
number of distinct actual stationary targets, with coincident parameters
retained as distinct points for the later multiplicity sum. -/
theorem component_count_le_stationary_targets (h f q : Polynomial ℂ) (hh : h ≠ 0)
    (R : ℝ) (I : Set (ConnectedComponents (diskPreimage f q R)))
    (w : I → ℂ) (hw : ∀ i, w i ∈ planeClass f q R i.val)
    (hStationary : ∀ i, w i ∈ stationaryTargets h f q R) :
    Nat.card I ≤ Nat.card (stationaryTargets h f q R) := by
  letI := (stationaryTargets_finite h f q hh R).to_subtype
  let e : I → stationaryTargets h f q R := fun i => ⟨w i, hStationary i⟩
  apply Nat.card_le_card_of_injective e
  intro i j he
  exact selected_points_injective f q R I w hw (congrArg Subtype.val he)

end NLAComponentStationarySelection

end

/-! Exact stationary-root multiplicity pushforward and actual parameter-disk zero count. -/

noncomputable section

namespace NLAStationaryParameterCount

open Polynomial Set NLACriticalResultant
open scoped BigOperators Classical

theorem parameter_root_of_stationary_root (h f q : Polynomial ℂ) (hh : h ≠ 0)
    (hcop : IsCoprime f q) (w : ℂ) (hw : h.IsRoot w) (hq : q.eval w ≠ 0) :
    (criticalValuePolynomial f q h).IsRoot (f.eval w / q.eval w) := by
  have hwRoots : w ∈ h.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hh).mpr hw)
  have hPos : 0 < h.rootMultiplicity w := (Polynomial.rootMultiplicity_pos hh).mpr hw
  have hLe : h.rootMultiplicity w ≤
      (criticalValuePolynomial f q h).rootMultiplicity (f.eval w / q.eval w) := by
    rw [criticalValuePolynomial_rootMultiplicity f q h hh hcop]
    have hSingle := Finset.single_le_sum
      (fun z (_ : z ∈ h.roots.toFinset) => Nat.zero_le
        (if q.eval z ≠ 0 ∧ f.eval z / q.eval z = f.eval w / q.eval w then h.rootMultiplicity z else 0)) hwRoots
    simpa [hq] using hSingle
  exact (Polynomial.rootMultiplicity_pos (criticalValuePolynomial_ne_zero f q h hh hcop)).mp
    (hPos.trans_le hLe)

/-- Push the stationary-root multiplicities through their actual rational
parameter values. Tied values add; none is counted only once by accident. -/
theorem sum_parameter_multiplicities (h f q : Polynomial ℂ) (hh : h ≠ 0)
    (hcop : IsCoprime f q) (T : Finset ℂ) :
    (∑ t ∈ T, (criticalValuePolynomial f q h).rootMultiplicity t) =
      ∑ w ∈ h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ f.eval w / q.eval w ∈ T),
        h.rootMultiplicity w := by
  simp_rw [criticalValuePolynomial_rootMultiplicity f q h hh hcop]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hMem : f.eval w / q.eval w ∈ T
  · rw [Finset.sum_eq_single (f.eval w / q.eval w)]
    · simp [hMem]
    · intro t ht hne
      exact ite_eq_right (fun he => hne he.2.symm)
    · exact fun hNot => False.elim (hNot hMem)
  · have hZero : ∀ t ∈ T,
        (if q.eval w ≠ 0 ∧ f.eval w / q.eval w = t then h.rootMultiplicity w else 0) = 0 := by
      intro t ht
      exact ite_eq_right (fun he : q.eval w ≠ 0 ∧ f.eval w / q.eval w = t =>
        hMem (he.2.symm ▸ ht))
    rw [Finset.sum_eq_zero hZero]
    simp [hMem]

/-- The number of distinct stationary points captured inside the parameter
disk is bounded by the actual parameter-zero multiplicity sum. -/
theorem stationary_points_le_parameter_zeros (h f q : Polynomial ℂ) (hh : h ≠ 0)
    (hcop : IsCoprime f q) (R : ℝ) :
    (h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ ‖f.eval w / q.eval w‖ < R)).card ≤
      ∑ t ∈ (criticalValuePolynomial f q h).roots.toFinset.filter (fun t => ‖t‖ < R),
        (criticalValuePolynomial f q h).rootMultiplicity t := by
  let M := h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ ‖f.eval w / q.eval w‖ < R)
  let T := (criticalValuePolynomial f q h).roots.toFinset.filter (fun t => ‖t‖ < R)
  have hG : criticalValuePolynomial f q h ≠ 0 := criticalValuePolynomial_ne_zero f q h hh hcop
  have hFilter : h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ f.eval w / q.eval w ∈ T) = M := by
    ext w
    dsimp only [M]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hq, ht⟩
      exact ⟨hw, hq, (Finset.mem_filter.mp ht).2⟩
    · rintro ⟨hw, hq, hNorm⟩
      refine ⟨hw, hq, Finset.mem_filter.mpr ⟨?_, hNorm⟩⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG).mpr
        (parameter_root_of_stationary_root h f q hh hcop w
          ((Polynomial.mem_roots hh).mp (Multiset.mem_toFinset.mp hw)) hq))
  have hCount : M.card ≤ ∑ w ∈ M, h.rootMultiplicity w := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro w hw
    exact Nat.succ_le_iff.mpr ((Polynomial.rootMultiplicity_pos hh).mpr
      ((Polynomial.mem_roots hh).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1)))
  change M.card ≤ ∑ t ∈ T, (criticalValuePolynomial f q h).rootMultiplicity t
  rw [sum_parameter_multiplicities h f q hh hcop T, hFilter]
  exact hCount

end NLAStationaryParameterCount

end

/-! Actual pointwise polynomial orders imply scaled open-inner closed-outer multiplicity counts. -/

noncomputable section

namespace NLAPolynomialDiskCount

open Polynomial
open scoped BigOperators Classical

def openRootCount (p : Polynomial ℂ) (R : ℝ) : ℕ :=
  ∑ t ∈ p.roots.toFinset.filter (fun t => ‖t‖ < R), p.rootMultiplicity t

def closedRootCount (p : Polynomial ℂ) (R : ℝ) : ℕ :=
  ∑ t ∈ p.roots.toFinset.filter (fun t => ‖t‖ ≤ R), p.rootMultiplicity t

/-- Pointwise actual polynomial orders give the corresponding weighted zero
count bound, retaining the source's open-inner/closed-outer radius convention. -/
theorem scaled_open_count_le_closed_count_of_orders (p q : Polynomial ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) (R S : ℝ) (hRS : R ≤ S)
    (hOrder : ∀ t : ℂ, m * p.rootMultiplicity t ≤ q.rootMultiplicity t) :
    m * openRootCount p R ≤ closedRootCount q S := by
  by_cases hm : m = 0
  · simpa only [hm, zero_mul] using Nat.zero_le (closedRootCount q S)
  have hmPos : 0 < m := Nat.pos_of_ne_zero hm
  let A := p.roots.toFinset.filter (fun t => ‖t‖ < R)
  let B := q.roots.toFinset.filter (fun t => ‖t‖ ≤ S)
  have hSub : A ⊆ B := by
    intro t ht
    obtain ⟨htRoot, htNorm⟩ := Finset.mem_filter.mp ht
    have hRoot : p.IsRoot t := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp htRoot)
    have hPos : 0 < q.rootMultiplicity t :=
      (Nat.mul_pos hmPos ((Polynomial.rootMultiplicity_pos hp).mpr hRoot)).trans_le (hOrder t)
    have hQRoot : q.IsRoot t := (Polynomial.rootMultiplicity_pos hq).mp hPos
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hQRoot),
      htNorm.le.trans hRS⟩
  change m * (∑ t ∈ A, p.rootMultiplicity t) ≤ ∑ t ∈ B, q.rootMultiplicity t
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun t ht => hOrder t)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun t ht hNot => Nat.zero_le _))

theorem open_count_le_closed_count_of_orders (p q : Polynomial ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (R S : ℝ) (hRS : R ≤ S)
    (hOrder : ∀ t : ℂ, p.rootMultiplicity t ≤ q.rootMultiplicity t) :
    openRootCount p R ≤ closedRootCount q S := by
  simpa only [one_mul] using scaled_open_count_le_closed_count_of_orders p q hp hq 1 R S hRS
    (by simpa only [one_mul] using hOrder)

theorem open_count_le_closed_count (p : Polynomial ℂ) (hp : p ≠ 0)
    (R S : ℝ) (hRS : R ≤ S) : openRootCount p R ≤ closedRootCount p S :=
  open_count_le_closed_count_of_orders p p hp hp R S hRS (fun _ => le_rfl)

end NLAPolynomialDiskCount

end

/-! Actual squared stationary-resultant orders pay twice the stationary target count in the full discriminant. -/

noncomputable section

namespace NLAStationaryDiscriminantCount

open Polynomial NLAGcdPencilReduction NLAPencilCollisionMultiplicity
open NLAStationaryParameterCount NLAPolynomialDiskCount
open scoped Classical

theorem reduced_stationary_resultant_ne_zero (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    reducedStationaryResultant p q ≠ 0 := by
  rw [reducedStationaryResultant_eq_criticalValuePolynomial p q hp]
  exact NLACriticalResultant.criticalValuePolynomial_ne_zero _ _ _
    (stationaryFactor_ne_zero p q hp) (reduced_pair_coprime p q hq)

theorem twice_stationary_order_le_full (p q g : Polynomial ℂ) (hp : p.Monic)
    (hSimple : p.Separable) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (t : ℂ) :
    2 * (reducedStationaryResultant p q).rootMultiplicity t ≤ g.rootMultiplicity t := by
  rw [actual_discriminant_rootMultiplicity p q g hp hSimple hq hdeg hG,
    reducedStationaryResultant_rootMultiplicity p q hp.ne_zero hq]
  omega

/-- Captured stationary roots are distinct spatial points. Their actual
parameter multiplicities, including tied values, pay twice their count in
the full discriminant within the larger closed source radius. -/
theorem twice_stationary_points_le_full_closed_count (p q g : Polynomial ℂ) (hp : p.Monic)
    (hSimple : p.Separable) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (R S : ℝ) (hRS : R ≤ S) :
    2 * ((stationaryFactor p q).roots.toFinset.filter (fun w =>
      (movingDenominator p q).eval w ≠ 0 ∧
      ‖(movingNumerator p q).eval w / (movingDenominator p q).eval w‖ < R)).card ≤
      closedRootCount g S := by
  have hCount := stationary_points_le_parameter_zeros
    (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q)
    (stationaryFactor_ne_zero p q hp.ne_zero) (reduced_pair_coprime p q hq) R
  rw [← reducedStationaryResultant_eq_criticalValuePolynomial p q hp.ne_zero] at hCount
  change ((stationaryFactor p q).roots.toFinset.filter (fun w =>
      (movingDenominator p q).eval w ≠ 0 ∧
      ‖(movingNumerator p q).eval w / (movingDenominator p q).eval w‖ < R)).card ≤
    openRootCount (reducedStationaryResultant p q) R at hCount
  exact (Nat.mul_le_mul_left 2 hCount).trans
    (scaled_open_count_le_closed_count_of_orders (reducedStationaryResultant p q) g
      (reduced_stationary_resultant_ne_zero p q hp.ne_zero hq)
      (actual_discriminant_polynomial_ne_zero p q g hp hSimple hdeg hG)
      2 R S hRS (twice_stationary_order_le_full p q g hp hSimple hq hdeg hG))

end NLAStationaryDiscriminantCount

end

/-! Actual marked degree-one indices inject into distinct actual stationary captures with tied parameter multiplicities retained. -/

noncomputable section

namespace NLADegreeOneStationaryCount

open Set Function Topology Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy
  NLAGcdPencilReduction NLAActualDegreeOneBranch NLAComponentStationarySelection
  DeterministicSpectralRegularisation
open scoped BigOperators Classical Matrix.Norms.L2Operator

/-- In an actual degree-one regular component, two points over zero coincide. -/
theorem zero_points_eq_of_degree_one (p q : Polynomial ℂ) (R : ℝ)
    (a b : diskPreimage p q R) (b₀ : diskRegularValues p q R) (hb₀ : b₀.val = 0)
    (ha : rationalMap p q a.val = 0) (hb : rationalMap p q b.val = 0)
    (hClass : ConnectedComponents.mk b = ConnectedComponents.mk a)
    (hOne : Nat.card (componentRegularMap p q R a ⁻¹' {b₀}) = 1) : a = b := by
  let ar : rationalMap p q ⁻¹' diskRegularValues p q R := ⟨a.val, by
    change rationalMap p q a.val ∈ diskRegularValues p q R
    rw [ha, ← hb₀]
    exact b₀.property⟩
  let br : rationalMap p q ⁻¹' diskRegularValues p q R := ⟨b.val, by
    change rationalMap p q b.val ∈ diskRegularValues p q R
    rw [hb, ← hb₀]
    exact b₀.property⟩
  let af : componentRegularMap p q R a ⁻¹' {b₀} := ⟨⟨ar, by
    change diskRegularForget p q R ar ∈ connectedComponent a
    have he : diskRegularForget p q R ar = a := rfl
    rw [he]
    exact mem_connectedComponent⟩, by
      apply Subtype.ext
      exact ha.trans hb₀.symm⟩
  let bf : componentRegularMap p q R a ⁻¹' {b₀} := ⟨⟨br, by
    change diskRegularForget p q R br ∈ connectedComponent a
    have he : diskRegularForget p q R br = b := rfl
    rw [he]
    exact ConnectedComponents.coe_eq_coe'.mp hClass⟩, by
      apply Subtype.ext
      exact hb.trans hb₀.symm⟩
  letI := (Nat.card_eq_one_iff_unique.mp hOne).1
  have he := congrArg (fun z : componentRegularMap p q R a ⁻¹' {b₀} => z.val.val.val.val)
    (Subsingleton.elim af bf)
  apply Subtype.ext
  apply Subtype.ext
  exact he

/-- An injective family of actual zero-fiber points in degree-one components
has an injective actual component map. -/
theorem zero_index_component_injective {ι : Type*} (p q : Polynomial ℂ) (R : ℝ)
    (z : ι → diskPreimage p q R) (hz : Injective z)
    (b₀ : diskRegularValues p q R) (hb₀ : b₀.val = 0)
    (hZero : ∀ i, rationalMap p q (z i).val = 0)
    (hOne : ∀ i, Nat.card (componentRegularMap p q R (z i) ⁻¹' {b₀}) = 1) :
    Injective (fun i => ConnectedComponents.mk (z i)) := by
  intro i j hClass
  exact hz (zero_points_eq_of_degree_one p q R (z i) (z j) b₀ hb₀
    (hZero i) (hZero j) hClass.symm (hOne i))

theorem planeComponent_eq_planeClass (p q : Polynomial ℂ) (R : ℝ)
    (a : diskPreimage p q R) :
    planeComponent p q R a = planeClass p q R (ConnectedComponents.mk a) := by
  ext w
  constructor
  · rintro ⟨z, hz, hzw⟩
    refine ⟨z, ?_, hzw⟩
    exact ConnectedComponents.coe_eq_coe'.mp
      ((ConnectedComponents.coe_eq_coe'.mpr hz).trans (representative_class p q R _).symm)
  · rintro ⟨z, hz, hzw⟩
    refine ⟨z, ?_, hzw⟩
    exact ConnectedComponents.coe_eq_coe'.mp
      ((ConnectedComponents.coe_eq_coe'.mpr hz).trans (representative_class p q R _))

/-- The finite set of actual stationary target points is exactly the filtered
root set used by the rational-parameter multiplicity theorem. -/
theorem stationaryTargets_card_eq (h f q : Polynomial ℂ) (hh : h ≠ 0) (R : ℝ) :
    Nat.card (stationaryTargets h f q R) =
      (h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ ‖f.eval w / q.eval w‖ < R)).card := by
  have hSet : stationaryTargets h f q R =
      (↑(h.roots.toFinset.filter (fun w => q.eval w ≠ 0 ∧ ‖f.eval w / q.eval w‖ < R)) : Set ℂ) := by
    ext w
    simp only [stationaryTargets, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Multiset.mem_toFinset, Polynomial.mem_roots hh, Polynomial.IsRoot, rationalValue]
  rw [hSet]
  exact Nat.card_eq_finsetCard _

theorem stationaryTargets_card_le_parameter_multiplicities (h f q : Polynomial ℂ)
    (hh : h ≠ 0) (hcop : IsCoprime f q) (R : ℝ) :
    Nat.card (stationaryTargets h f q R) ≤
      ∑ t ∈ (NLACriticalResultant.criticalValuePolynomial f q h).roots.toFinset.filter (fun t => ‖t‖ < R),
        (NLACriticalResultant.criticalValuePolynomial f q h).rootMultiplicity t := by
  rw [stationaryTargets_card_eq h f q hh R]
  exact NLAStationaryParameterCount.stationary_points_le_parameter_zeros h f q hh hcop R


theorem criticalValuePolynomial_eq_stationaryResultant (h f q : Polynomial ℂ) (hh : h.Monic) :
    NLACriticalResultant.criticalValuePolynomial f q h =
      NLADiscriminantProduct.stationaryResultantPolynomial h f q := by
  change Polynomial.C (h.leadingCoeff ^ f.natDegree) *
    NLADiscriminantProduct.stationaryResultantPolynomial h f q =
      NLADiscriminantProduct.stationaryResultantPolynomial h f q
  rw [hh.leadingCoeff, one_pow, Polynomial.C_1, one_mul]

theorem stationaryTargets_card_le_resultant_multiplicities (h f q : Polynomial ℂ)
    (hh : h.Monic) (hcop : IsCoprime f q) (R : ℝ) :
    Nat.card (stationaryTargets h f q R) ≤
      ∑ t ∈ (NLADiscriminantProduct.stationaryResultantPolynomial h f q).roots.toFinset.filter (fun t => ‖t‖ < R),
        (NLADiscriminantProduct.stationaryResultantPolynomial h f q).rootMultiplicity t := by
  simpa only [criticalValuePolynomial_eq_stationaryResultant h f q hh] using
    stationaryTargets_card_le_parameter_multiplicities h f q hh.ne_zero hcop R

/-- Exact matrix/pencil data only; no component, inverse, or capture witness. -/
structure SimpleMatrixPencil (n : ℕ) where
  B : CMatrix n
  X : CMatrix n
  W : CMatrix n
  eigenvals : Fin n → ℂ
  hXW : X * W = 1
  hWX : W * X = 1
  hB : B = X * Matrix.diagonal eigenvals * W
  hSimple : Function.Injective eigenvals
  u : Fin n → ℂ
  v : Fin n → ℂ

def markedDegreeOneIndices {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) : Set (Fin n) :=
  {i | ∃ hMark : 4 * NLASpectralBounds.nearestGap D.eigenvals i <
      r * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖,
    movingComponentDegree D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v i
      (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v i r hMark)
      R (hr.trans hrR) = 1}

def markedOldPoint {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (a : markedDegreeOneIndices hn D r R hr hrR) :
    diskPreimage (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
      (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R :=
  movingOldRootDiskPoint D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v a.val
    (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v a.val r a.property.choose)
    R (hr.trans hrR)

theorem markedOldPoint_injective {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) : Injective (markedOldPoint hn D r R hr hrR) := by
  intro a b he
  have hVal := congrArg (fun z : diskPreimage (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
    (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R => z.val.val) he
  apply Subtype.ext
  exact D.hSimple hVal

theorem markedOldPoint_zero {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (a : markedDegreeOneIndices hn D r R hr hrR) :
    rationalMap (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
      (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
      (markedOldPoint hn D r R hr hrR a).val = 0 := by
  change (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)).eval (D.eigenvals a.val) /
    (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)).eval (D.eigenvals a.val) = 0
  rw [matrix_old_root_moving D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v a.val
    (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v a.val r a.property.choose), zero_div]

def markedOldComponent {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (a : markedDegreeOneIndices hn D r R hr hrR) :
    ConnectedComponents (diskPreimage (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
      (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R) :=
  ConnectedComponents.mk (markedOldPoint hn D r R hr hrR a)

theorem markedOldComponent_injective {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) : Injective (markedOldComponent hn D r R hr hrR) := by
  apply zero_index_component_injective _ _ R (markedOldPoint hn D r R hr hrR)
    (markedOldPoint_injective hn D r R hr hrR)
    (movingZeroBase D.B D.X D.W D.eigenvals D.hWX D.hB D.hSimple D.u D.v R (hr.trans hrR)) rfl
    (markedOldPoint_zero hn D r R hr hrR)
  intro a
  exact a.property.choose_spec

def markedDegreeOneComponents {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) := Set.range (markedOldComponent hn D r R hr hrR)

def markedIndexComponentEquiv {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    markedDegreeOneIndices hn D r R hr hrR ≃ markedDegreeOneComponents hn D r R hr hrR :=
  Equiv.ofInjective _ (markedOldComponent_injective hn D r R hr hrR)

theorem marked_indices_card_eq_components {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    Nat.card (markedDegreeOneIndices hn D r R hr hrR) =
      Nat.card (markedDegreeOneComponents hn D r R hr hrR) :=
  Nat.card_congr (markedIndexComponentEquiv hn D r R hr hrR)


/-- Each actual marked degree-one index has a captured actual stationary
point in its own actual plane component, strictly inside the parameter disk. -/
theorem marked_index_stationary_capture {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r)
    (a : markedDegreeOneIndices hn D r R hr hrR) :
    ∃ w : ℂ,
      w ∈ planeComponent (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R
        (markedOldPoint hn D r R hr hrR a) ∧
      w ∈ stationaryTargets (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R := by
  obtain ⟨j, φ, t, hji, hGapEq, hMin, hφ0, ha, hi, hImage, ht, ht2r, hT0,
      hAt, hStationary, hDenom, hValue, hResultant⟩ :=
    source_marked_degree_one_stationary_collision hn D.B D.X D.W D.eigenvals
      D.hXW D.hWX D.hB D.hSimple D.u D.v a.val r R hr hrR hRr a.property.choose a.property.choose_spec
  refine ⟨D.eigenvals j, ?_, hStationary, hDenom, ?_⟩
  · have hMem : D.eigenvals j ∈ φ '' Metric.ball (0 : ℂ) R :=
      ⟨t, by simpa only [Metric.mem_ball, dist_zero_right] using ht, hAt⟩
    rw [hImage] at hMem
    exact hMem
  · rw [hValue]
    exact ht

theorem marked_component_stationary_capture {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r)
    (c : markedDegreeOneComponents hn D r R hr hrR) :
    ∃ w : ℂ,
      w ∈ planeClass (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R c.val ∧
      w ∈ stationaryTargets (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R := by
  let e := markedIndexComponentEquiv hn D r R hr hrR
  let a := e.symm c
  obtain ⟨w, hw, hTarget⟩ := marked_index_stationary_capture hn D r R hr hrR hRr a
  have hClass : markedOldComponent hn D r R hr hrR a = c.val :=
    congrArg Subtype.val (e.apply_symm_apply c)
  rw [planeComponent_eq_planeClass] at hw
  change w ∈ planeClass _ _ R (markedOldComponent hn D r R hr hrR a) at hw
  rw [hClass] at hw
  exact ⟨w, hw, hTarget⟩

/-- The stationary points are selected from proved captures and are distinct
by actual component disjointness. Their rational parameter values may tie. -/
theorem exists_injective_stationary_captures {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r) :
    ∃ w : markedDegreeOneComponents hn D r R hr hrR → ℂ,
      (∀ c, w c ∈ planeClass (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R c.val) ∧
      (∀ c, w c ∈ stationaryTargets (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R) ∧
      Injective w := by
  classical
  choose w hw hTarget using marked_component_stationary_capture hn D r R hr hrR hRr
  exact ⟨w, hw, hTarget, selected_points_injective _ _ R _ w hw⟩

/-- Source-facing global count of all strictly marked old indices whose
actual moving component has degree one. No selection witness is supplied. -/
theorem marked_degree_one_indices_le_stationary_targets {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r) :
    Nat.card (markedDegreeOneIndices hn D r R hr hrR) ≤
      Nat.card (stationaryTargets (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)) R) := by
  obtain ⟨w, hw, hTarget, hInjective⟩ := exists_injective_stationary_captures hn D r R hr hrR hRr
  rw [marked_indices_card_eq_components hn D r R hr hrR]
  exact component_count_le_stationary_targets _ _ _
    (stationaryFactor_monic D.B.charpoly _ D.B.charpoly_monic.ne_zero).ne_zero R _ w hw hTarget

/-- Tied collision parameters are counted with their full multiplicity in
the actual stationary resultant; the strict source radii are unchanged. -/
theorem marked_degree_one_indices_le_resultant_zero_multiplicities {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r) :
    Nat.card (markedDegreeOneIndices hn D r R hr hrR) ≤
      ∑ t ∈ (NLADiscriminantProduct.stationaryResultantPolynomial
        (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
        (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))).roots.toFinset.filter
          (fun t => ‖t‖ < R),
        (NLADiscriminantProduct.stationaryResultantPolynomial
          (stationaryFactor D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
          (movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))
          (movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v))).rootMultiplicity t := by
  classical
  by_cases hNonempty : Nonempty (markedDegreeOneIndices hn D r R hr hrR)
  · obtain ⟨a⟩ := hNonempty
    have hQ := matrix_coefficient_ne_zero_of_overlap D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB
      D.hSimple D.u D.v a.val
      (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v a.val r a.property.choose)
    exact (marked_degree_one_indices_le_stationary_targets hn D r R hr hrR hRr).trans
      (stationaryTargets_card_le_resultant_multiplicities _ _ _
        (stationaryFactor_monic D.B.charpoly _ D.B.charpoly_monic.ne_zero)
        (reduced_pair_coprime _ _ hQ) R)
  · letI : IsEmpty (markedDegreeOneIndices hn D r R hr hrR) := not_nonempty_iff.mp hNonempty
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end NLADegreeOneStationaryCount

end

/-! Actual full regular disk cover, canonical connected-component partition and common-fiber zero-degree identities. -/

noncomputable section

namespace NLARegularDiskComponentPartition

open Set Function Topology Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLADiskSlitTransport
  NLAFiniteDiskComponents NLAComponentZeroDegree NLAComponentStationarySelection

abbrev regularDiskTotal (p q : Polynomial ℂ) (R : ℝ) :=
  rationalMap p q ⁻¹' diskRegularValues p q R

def regularDiskBaseMap (p q : Polynomial ℂ) (R : ℝ) :
    regularDiskTotal p q R → diskRegularValues p q R :=
  (diskRegularValues p q R).restrictPreimage (rationalMap p q)

/-- The caller's actual combined disk-to-plane coordinate is used unchanged. -/
def regularDiskMap (p q : Polynomial ℂ) (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) :
    regularDiskTotal p q R → ((transportedCriticalValues p q R τ)ᶜ : Set ℂ) :=
  regularBaseHomeomorph p q R τ ∘ regularDiskBaseMap p q R

theorem regularDiskBaseMap_continuous (p q : Polynomial ℂ) (R : ℝ) :
    Continuous (regularDiskBaseMap p q R) := (rationalMap_continuous p q).restrictPreimage

theorem regularDiskBaseMap_covering (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) :
    IsCoveringMap (regularDiskBaseMap p q R) :=
  ((rationalMap_coveringOn_regularValues p q hq hdeg hcop).mono inter_subset_right).isCoveringMap_restrictPreimage

theorem regularDiskBaseMap_proper (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) :
    IsProperMap (regularDiskBaseMap p q R) :=
  proper_restrictPreimage_of_finite_fibers (rationalMap_isProperMap p q hq hdeg hcop)
    (rationalMap_finite_fibers p q hdeg) _

theorem regularDiskBaseMap_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) :
    Surjective (regularDiskBaseMap p q R) := by
  intro y
  obtain ⟨z, hz⟩ := rationalMap_surjective p q hq hdeg hcop y.val
  refine ⟨⟨z, ?_⟩, Subtype.ext hz⟩
  change rationalMap p q z ∈ diskRegularValues p q R
  rw [hz]
  exact y.property

theorem regularDiskBaseMap_finite_fibers (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (R : ℝ) (y : diskRegularValues p q R) :
    (regularDiskBaseMap p q R ⁻¹' {y}).Finite :=
  finite_fibers_restrictPreimage (rationalMap_finite_fibers p q hdeg) _ y

theorem regularDiskMap_continuous (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) : Continuous (regularDiskMap p q R τ) :=
  (regularBaseHomeomorph p q R τ).continuous.comp (regularDiskBaseMap_continuous p q R)

theorem regularDiskMap_covering (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) : IsCoveringMap (regularDiskMap p q R τ) :=
  (regularDiskBaseMap_covering p q hq hdeg hcop R).homeomorph_comp (regularBaseHomeomorph p q R τ)

theorem regularDiskMap_proper (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) : IsProperMap (regularDiskMap p q R τ) :=
  (regularBaseHomeomorph p q R τ).isProperMap.comp (regularDiskBaseMap_proper p q hq hdeg hcop R)

theorem regularDiskMap_surjective (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) : Surjective (regularDiskMap p q R τ) :=
  (regularBaseHomeomorph p q R τ).surjective.comp (regularDiskBaseMap_surjective p q hq hdeg hcop R)

theorem regularDiskMap_fiber_eq (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    regularDiskMap p q R τ ⁻¹' {y} =
      regularDiskBaseMap p q R ⁻¹' {(regularBaseHomeomorph p q R τ).symm y} := by
  ext z
  change regularBaseHomeomorph p q R τ (regularDiskBaseMap p q R z) = y ↔
    regularDiskBaseMap p q R z = (regularBaseHomeomorph p q R τ).symm y
  constructor
  · intro h
    exact (regularBaseHomeomorph p q R τ).injective
      (h.trans ((regularBaseHomeomorph p q R τ).apply_symm_apply y).symm)
  · intro h
    exact (congrArg (regularBaseHomeomorph p q R τ) h).trans
      ((regularBaseHomeomorph p q R τ).apply_symm_apply y)

theorem regularDiskMap_finite_fibers (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    (regularDiskMap p q R τ ⁻¹' {y}).Finite := by
  rw [regularDiskMap_fiber_eq]
  exact regularDiskBaseMap_finite_fibers p q hdeg R _

/-- Actual whole-disk connected component, restricted to the regular total. -/
def componentBlock (p q : Polynomial ℂ) (R : ℝ)
    (c : ConnectedComponents (diskPreimage p q R)) : Set (regularDiskTotal p q R) :=
  componentRegularSet p q R (representative p q R c)

theorem componentBlock_clopen (p q : Polynomial ℂ) (R : ℝ)
    (c : ConnectedComponents (diskPreimage p q R)) : IsClopen (componentBlock p q R c) :=
  componentRegularSet_clopen p q R _

theorem componentBlock_pathConnected (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (R : ℝ) (c : ConnectedComponents (diskPreimage p q R)) :
    PathConnectedSpace (componentBlock p q R c) :=
  componentRegularSet_pathConnectedSpace p q hdeg R _

theorem componentBlock_preconnected (p q : Polynomial ℂ) (hdeg : q.degree < p.degree)
    (R : ℝ) (c : ConnectedComponents (diskPreimage p q R)) :
    PreconnectedSpace (componentBlock p q R c) := by
  letI := componentBlock_pathConnected p q hdeg R c
  infer_instance

theorem componentBlock_disjoint (p q : Polynomial ℂ) (R : ℝ)
    (c d : ConnectedComponents (diskPreimage p q R)) (hcd : c ≠ d) :
    Disjoint (componentBlock p q R c) (componentBlock p q R d) := by
  apply Set.disjoint_left.mpr
  intro z hc hd
  have hzc : ConnectedComponents.mk (diskRegularForget p q R z) = c :=
    (ConnectedComponents.coe_eq_coe'.mpr hc).trans (representative_class p q R c)
  have hzd : ConnectedComponents.mk (diskRegularForget p q R z) = d :=
    (ConnectedComponents.coe_eq_coe'.mpr hd).trans (representative_class p q R d)
  exact hcd (hzc.symm.trans hzd)

theorem componentBlock_exists_unique (p q : Polynomial ℂ) (R : ℝ)
    (z : regularDiskTotal p q R) :
    ∃! c : ConnectedComponents (diskPreimage p q R), z ∈ componentBlock p q R c := by
  refine ⟨ConnectedComponents.mk (diskRegularForget p q R z), ?_, ?_⟩
  · apply ConnectedComponents.coe_eq_coe'.mp
    exact (representative_class p q R _).symm
  · intro c hc
    exact ((ConnectedComponents.coe_eq_coe'.mpr hc).trans (representative_class p q R c)).symm


/-- The actual covering map on the canonical regular component block. -/
def componentBlockMap (p q : Polynomial ℂ) (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R)) (z : componentBlock p q R c) :
    ((transportedCriticalValues p q R τ)ᶜ : Set ℂ) := regularDiskMap p q R τ z.val

/-- Change of target coordinate on the same actual component fiber. -/
def componentFiberEquiv (p q : Polynomial ℂ) (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    (componentBlockMap p q R τ c ⁻¹' {y}) ≃
      (componentRegularMap p q R (representative p q R c) ⁻¹'
        {(regularBaseHomeomorph p q R τ).symm y}) where
  toFun z := ⟨z.val, by
    apply (regularBaseHomeomorph p q R τ).injective
    exact z.property.trans ((regularBaseHomeomorph p q R τ).apply_symm_apply y).symm⟩
  invFun z := ⟨z.val, (congrArg (regularBaseHomeomorph p q R τ) z.property).trans
    ((regularBaseHomeomorph p q R τ).apply_symm_apply y)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem componentFiberEquiv_val (p q : Polynomial ℂ) (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ))
    (z : componentBlockMap p q R τ c ⁻¹' {y}) : (componentFiberEquiv p q R τ c y z).val = z.val := rfl

theorem componentBlockMap_fiber_card_positive (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    0 < Nat.card (componentBlockMap p q R τ c ⁻¹' {y}) := by
  rw [Nat.card_congr (componentFiberEquiv p q R τ c y)]
  exact componentRegularMap_fiber_card_pos p q hq hdeg hcop R _ _

/-- Every actual common-fiber cardinality is the actual zero-root partition degree. -/
theorem componentBlockMap_fiber_card_eq_zero_degree (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (hR : 0 < R)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    Nat.card (componentBlockMap p q R τ c ⁻¹' {y}) =
      Nat.card (zeroComponent p q R hR ⁻¹' {c}) := by
  rw [Nat.card_congr (componentFiberEquiv p q R τ c y)]
  symm
  simpa only [representative_class] using component_degree_eq_regular_fiber_card
    p q hq hdeg hcop R hR hZeroRegular (representative p q R c)
    ((regularBaseHomeomorph p q R τ).symm y)

/-- Cast complex-valued projection fibers to the same subtype-valued fibers. -/
def componentPlaneFiberEquiv (p q : Polynomial ℂ) (R : ℝ) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    ((fun z : componentBlock p q R c => (regularDiskMap p q R τ z.val).val) ⁻¹' {y.val}) ≃
      (componentBlockMap p q R τ c ⁻¹' {y}) where
  toFun z := ⟨z.val, Subtype.ext z.property⟩
  invFun z := ⟨z.val, congrArg Subtype.val z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem component_projection_fiber_card_eq_zero_degree (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (hR : 0 < R)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ)
    (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    Nat.card ((fun z : componentBlock p q R c => (regularDiskMap p q R τ z.val).val) ⁻¹' {y.val}) =
      Nat.card (zeroComponent p q R hR ⁻¹' {c}) :=
  (Nat.card_congr (componentPlaneFiberEquiv p q R τ c y)).trans
    (componentBlockMap_fiber_card_eq_zero_degree p q hq hdeg hcop R hR hZeroRegular τ c y)

theorem component_projection_fiber_card_positive (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (c : ConnectedComponents (diskPreimage p q R))
    (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ)) :
    0 < Nat.card ((fun z : componentBlock p q R c => (regularDiskMap p q R τ z.val).val) ⁻¹' {y.val}) := by
  rw [Nat.card_congr (componentPlaneFiberEquiv p q R τ c y)]
  exact componentBlockMap_fiber_card_positive p q hq hdeg hcop R τ c y

theorem componentBlock_exhaust (p q : Polynomial ℂ) (R : ℝ) (z : regularDiskTotal p q R) :
    ∃ c : ConnectedComponents (diskPreimage p q R), z ∈ componentBlock p q R c :=
  (componentBlock_exists_unique p q R z).exists

theorem componentBlock_fiber_partition (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (y : ((transportedCriticalValues p q R τ)ᶜ : Set ℂ))
    (z : regularDiskMap p q R τ ⁻¹' {y}) :
    ∃! c : ConnectedComponents (diskPreimage p q R), z.val ∈ componentBlock p q R c :=
  componentBlock_exists_unique p q R z.val

theorem component_index_finite (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ) (hR : 0 < R)
    (hZeroRegular : (0 : ℂ) ∈ regularValues p q) : Finite (ConnectedComponents (diskPreimage p q R)) :=
  finite_disk_components p q hq hdeg hcop R hR hZeroRegular

end NLARegularDiskComponentPartition

end

/-! Actual transported canonical cell partition lies explicitly in the actual disk regular-value base. -/

noncomputable section

namespace NLARegularComponentPartition

open Set Topology Polynomial NLAProperRationalMap NLARationalCover NLAComponentMonodromy
open NLAPowerMapMonodromy NLALocalSheetBlocks NLAHomeomorphicNeighborhoods
open NLARationalTransportedBlocks NLARationalComponentCells

theorem exists_transported_finite_puncture_avoidance (K : Set ℂ) (hK : K.Finite)
    {Z : Set ℂ} (τ : Z ≃ₜ ℂ) (t : Z) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r ≤ r₀ → transportedPuncturedBall τ t r ⊆ Kᶜ := by
  have hFinite : (K \ {t.val}).Finite := hK.sdiff
  have ht : t.val ∈ (K \ {t.val})ᶜ := by simp
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hFinite.isClosed.isOpen_compl.mem_nhds ht)
  obtain ⟨r₀, hr₀, hOuter⟩ := exists_outer_radius τ t ε hε
  refine ⟨r₀, hr₀, ?_⟩
  intro r hrr z hz hzk
  have hOrig := hOuter r hrr hz
  exact hBall hOrig.1 ⟨hzk, hOrig.2⟩

/-- The actual transported base lies in the actual disk's regular values.
Thus the same connected cells can be cast into componentRegularSet without
assuming regularity from covering or injectivity. -/
theorem exists_regular_canonical_component_partition (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (t : Metric.ball (0 : ℂ) R) :
    ∃ χ V, rationalChartData p q t.val (centerNeighborhood p q R t) χ V ∧
      (∀ (c : rationalMap p q ⁻¹' {t.val}) (z : PoleFreeDomain q),
        z ∈ rationalCell p q t.val V c.val →
        ∃ hzDisk : rationalMap p q z ∈ Metric.ball (0 : ℂ) R,
          ConnectedComponents.mk (⟨z, hzDisk⟩ : diskPreimage p q R) = centerComponent p q R t c) ∧
      (∀ c d : rationalMap p q ⁻¹' {t.val}, c ≠ d →
        Disjoint (rationalCell p q t.val V c.val) (rationalCell p q t.val V d.val)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        transportedPuncturedBall τ t r ⊆ diskRegularValues p q R ∧
        (∀ z : PoleFreeDomain q, rationalMap p q z ∈ transportedPuncturedBall τ t r →
          ∃! c : rationalMap p q ⁻¹' {t.val}, z ∈ rationalCell p q t.val V c.val) ∧
        ∀ c : rationalMap p q ⁻¹' {t.val},
        IsClopen (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        IsCoveringMap (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        PathConnectedSpace (regularSheetSet (rationalMap p q) (transportedPuncturedBall τ t r)
          (rationalCell p q t.val V c.val)) ∧
        (∀ y : transportedPuncturedBall τ t r,
          Nonempty (PowerFiber ((fiberPolynomial p q t.val).rootMultiplicity c.val.val) ≃
            sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
              (rationalCell p q t.val V c.val) ⁻¹' {y})) ∧
        ∀ y : transportedPuncturedBall τ t r,
          Nat.card (sheetMap (rationalMap p q) (transportedPuncturedBall τ t r)
            (rationalCell p q t.val V c.val) ⁻¹' {y}) =
              (fiberPolynomial p q t.val).rootMultiplicity c.val.val := by
  obtain ⟨χ, V, hData, hAssignment, hDisjoint, r₁, hr₁, hBlocks⟩ :=
    exists_canonical_component_partition p q hq hdeg hcop R τ t
  obtain ⟨r₂, hr₂, hAvoid⟩ := exists_transported_finite_puncture_avoidance
    (criticalValues p q) (criticalValues_finite p q) τ t
  refine ⟨χ, V, hData, hAssignment, hDisjoint, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro r hr hrr
  have hRegular : transportedPuncturedBall τ t r ⊆ regularValues p q :=
    hAvoid r (hrr.trans (min_le_right _ _))
  have hDisk : transportedPuncturedBall τ t r ⊆ Metric.ball (0 : ℂ) R := by
    rintro z ⟨u, hu, rfl⟩
    exact u.property
  exact ⟨(fun z hz => ⟨hDisk hz, hRegular hz⟩), hBlocks r hr (hrr.trans (min_le_left _ _))⟩

end NLARegularComponentPartition

end

/-! Actual regular-fiber component labels and labelwise unique local center exhaustion. -/

noncomputable section

namespace NLAComponentFiberLabels

open Set Topology Polynomial NLAProperRationalMap NLARationalCover NLAComponentMonodromy
open NLAHomeomorphicNeighborhoods NLARationalTransportedBlocks NLARationalComponentCells

def fiberInDisk (p q : Polynomial ℂ) (R : ℝ) (y : diskRegularValues p q R)
    (a : rationalMap p q ⁻¹' {y.val}) : diskPreimage p q R :=
  ⟨a.val, by change rationalMap p q a.val ∈ Metric.ball 0 R; rw [show rationalMap p q a.val = y.val from a.property]; exact y.property.1⟩

def fiberComponentLabel (p q : Polynomial ℂ) (R : ℝ) (y : diskRegularValues p q R)
    (a : rationalMap p q ⁻¹' {y.val}) : ConnectedComponents (diskPreimage p q R) :=
  ConnectedComponents.mk (fiberInDisk p q R y a)

theorem component_label_of_cell (p q : Polynomial ℂ) (R : ℝ)
    (t : Metric.ball (0 : ℂ) R)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ)
    (hData : rationalChartData p q t.val (centerNeighborhood p q R t) χ V)
    (y : diskRegularValues p q R) (a : rationalMap p q ⁻¹' {y.val})
    (c : rationalMap p q ⁻¹' {t.val})
    (ha : a.val ∈ rationalCell p q t.val V c.val) :
    centerComponent p q R t c = fiberComponentLabel p q R y a := by
  obtain ⟨hDisk, hLabel⟩ := rational_cell_component_assignment p q R t χ V hData c a.val ha
  have hPoint : (⟨a.val, hDisk⟩ : diskPreimage p q R) = fiberInDisk p q R y a := Subtype.ext rfl
  exact hLabel.symm.trans (congrArg ConnectedComponents.mk hPoint)

/-- Uniqueness retains cell membership: several distinct center points may
belong to one component. No uniqueness by component label alone is asserted. -/
theorem unique_center_with_component_label (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (t : Metric.ball (0 : ℂ) R)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ)
    (hData : rationalChartData p q t.val (centerNeighborhood p q R t) χ V) (r : ℝ)
    (hExhaust : ∀ z : PoleFreeDomain q, rationalMap p q z ∈ transportedPuncturedBall τ t r →
      ∃! c : rationalMap p q ⁻¹' {t.val}, z ∈ rationalCell p q t.val V c.val)
    (y : diskRegularValues p q R) (hy : y.val ∈ transportedPuncturedBall τ t r)
    (a : rationalMap p q ⁻¹' {y.val}) :
    ∃! c : rationalMap p q ⁻¹' {t.val},
      a.val ∈ rationalCell p q t.val V c.val ∧
        centerComponent p q R t c = fiberComponentLabel p q R y a := by
  have haD : rationalMap p q a.val ∈ transportedPuncturedBall τ t r := by
    rw [show rationalMap p q a.val = y.val from a.property]
    exact hy
  obtain ⟨c, hc, hUnique⟩ := hExhaust a.val haD
  exact ⟨c, ⟨hc, component_label_of_cell p q R t χ V hData y a c hc⟩,
    fun d hd => hUnique d hd.1⟩

/-- The actual component-filtered center family exhausts exactly the actual
fiber points carrying that component label. This is the labelwise partition
input for restricted transition actions, not a supplied label assignment. -/
theorem unique_center_in_component (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (t : Metric.ball (0 : ℂ) R)
    (χ : PoleFreeDomain q → OpenPartialHomeomorph ℂ ℂ) (V : PoleFreeDomain q → Set ℂ)
    (hData : rationalChartData p q t.val (centerNeighborhood p q R t) χ V) (r : ℝ)
    (hExhaust : ∀ z : PoleFreeDomain q, rationalMap p q z ∈ transportedPuncturedBall τ t r →
      ∃! c : rationalMap p q ⁻¹' {t.val}, z ∈ rationalCell p q t.val V c.val)
    (y : diskRegularValues p q R) (hy : y.val ∈ transportedPuncturedBall τ t r)
    (a : rationalMap p q ⁻¹' {y.val}) (j : ConnectedComponents (diskPreimage p q R))
    (haLabel : fiberComponentLabel p q R y a = j) :
    ∃! c : {c : rationalMap p q ⁻¹' {t.val} // centerComponent p q R t c = j},
      a.val ∈ rationalCell p q t.val V c.val.val := by
  obtain ⟨c, hc, hUnique⟩ := unique_center_with_component_label p q R τ t χ V hData r hExhaust y hy a
  refine ⟨⟨c, hc.2.trans haLabel⟩, hc.1, ?_⟩
  intro d hd
  apply Subtype.ext
  exact hUnique d.val ⟨hd, d.property.trans haLabel.symm⟩

end NLAComponentFiberLabels

end

/-! Actual chart label blocks equal actual restricted fibers and explicit nested preimage identifications. -/

noncomputable section

namespace NLAChartLocalFiberTools

open Set NLACoverTransition NLACoverTransition.CoverChart NLAActualAtlasChargeBound

def chartBlockFiberEquiv {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] {f : E → X} {U : Set X}
    (χ : CoverChart f U A) (x : U) (S : Set E) :
    chartBlockLabels χ x S ≃ ((fun z : S => f z.val) ⁻¹' {x.val}) where
  toFun i := ⟨⟨χ.point i.val x, i.property⟩, χ.point_projects i.val x⟩
  invFun z := by
    let e : f ⁻¹' U := ⟨z.val.val, by
      change f z.val.val ∈ U
      rw [show f z.val.val = x.val from z.property]
      exact x.property⟩
    refine ⟨χ.label e, ?_⟩
    change χ.point (χ.label e) x ∈ S
    have he : χ.point (χ.label e) x = z.val.val := by
      have h := χ.point_label e
      simpa only [e, show f z.val.val = x.val from z.property] using h
    rw [he]
    exact z.val.property
  left_inv i := by
    apply Subtype.ext
    exact χ.label_eq_of_point_eq i.val x rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    have h := χ.point_label ⟨z.val.val, by
      change f z.val.val ∈ U
      rw [show f z.val.val = x.val from z.property]
      exact x.property⟩
    simpa only [show f z.val.val = x.val from z.property] using h

theorem chartBlock_card_eq_fiber {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] {f : E → X} {U : Set X}
    (χ : CoverChart f U A) (x : U) (S : Set E) :
    Nat.card (chartBlockLabels χ x S) = Nat.card ((fun z : S => f z.val) ⁻¹' {x.val}) :=
  Nat.card_congr (chartBlockFiberEquiv χ x S)

def nestedPreimageHomeomorph {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : E → X) (D Z : Set X) (hDZ : D ⊆ Z) :
    {z : f ⁻¹' Z // f z.val ∈ D} ≃ₜ (f ⁻¹' D) where
  toFun z := ⟨z.val.val, z.property⟩
  invFun z := ⟨⟨z.val, hDZ z.property⟩, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem nestedPreimageHomeomorph_coe {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : E → X) (D Z : Set X) (hDZ : D ⊆ Z) (z : {z : f ⁻¹' Z // f z.val ∈ D}) :
    (nestedPreimageHomeomorph f D Z hDZ z).val = z.val.val := rfl

theorem transported_set_membership {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Set X} (τ : Z ≃ₜ Y) (B : Set Y) (x : Z) :
    x.val ∈ (Subtype.val '' (τ ⁻¹' B)) ↔ τ x ∈ B := by
  constructor
  · rintro ⟨y, hy, he⟩
    change τ y ∈ B at hy
    have hyx : y = x := Subtype.ext he
    simpa only [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end NLAChartLocalFiberTools

end

/-! Constructed actual transported cell homeomorphisms, relative clopenness, connectedness and exact fiber cardinality. -/

noncomputable section

namespace NLATransportedLocalBlockTools

open Set NLAChartLocalFiberTools NLALocalSheetBlocks

variable {E : Type*} [TopologicalSpace E]

def transportedSet {Z : Set ℂ} (τ : Z ≃ₜ ℂ) (B : Set ℂ) : Set ℂ :=
  Subtype.val '' (τ ⁻¹' B)

theorem transportedSet_subset_domain {Z : Set ℂ} (τ : Z ≃ₜ ℂ) (B : Set ℂ) :
    transportedSet τ B ⊆ Z := by
  rintro z ⟨u, hu, rfl⟩
  exact u.property

def projectedRestriction (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ)
    (z : f ⁻¹' (Z ∩ Reg)) : ℂ := τ ⟨f z.val, z.property.1⟩

def projectedBlock (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ) (B : Set ℂ)
    (C : Set E) : Set (f ⁻¹' (Z ∩ Reg)) :=
  {z | projectedRestriction f Z Reg τ z ∈ B ∧ z.val ∈ C}

def localTotalHomeomorph (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ) (B : Set ℂ)
    (hReg : transportedSet τ B ⊆ Reg) :
    (projectedRestriction f Z Reg τ ⁻¹' B) ≃ₜ (f ⁻¹' transportedSet τ B) where
  toFun z := ⟨z.val.val,
    (transported_set_membership τ B ⟨f z.val.val, z.val.property.1⟩).mpr z.property⟩
  invFun z := by
    have hZ := transportedSet_subset_domain τ B z.property
    let v : f ⁻¹' (Z ∩ Reg) := ⟨z.val, hZ, hReg z.property⟩
    exact ⟨v, (transported_set_membership τ B ⟨f z.val, hZ⟩).mp z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def localBlockHomeomorph (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ) (B : Set ℂ)
    (C : Set E) (hReg : transportedSet τ B ⊆ Reg) :
    projectedBlock f Z Reg τ B C ≃ₜ regularSheetSet f (transportedSet τ B) C where
  toFun z := ⟨localTotalHomeomorph f Z Reg τ B hReg ⟨z.val, z.property.1⟩, z.property.2⟩
  invFun z :=
    let v := (localTotalHomeomorph f Z Reg τ B hReg).symm z.val
    ⟨v.val, v.property, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((localTotalHomeomorph f Z Reg τ B hReg).continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((localTotalHomeomorph f Z Reg τ B hReg).symm.continuous.comp
      continuous_subtype_val)).subtype_mk _

theorem projectedBlock_relative_clopen (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ)
    (B : Set ℂ) (C : Set E) (hReg : transportedSet τ B ⊆ Reg)
    (hC : IsClopen (regularSheetSet f (transportedSet τ B) C)) :
    IsClopen ((Subtype.val : (projectedRestriction f Z Reg τ ⁻¹' B) → (f ⁻¹' (Z ∩ Reg))) ⁻¹'
      projectedBlock f Z Reg τ B C) := by
  have he :
      ((Subtype.val : (projectedRestriction f Z Reg τ ⁻¹' B) → (f ⁻¹' (Z ∩ Reg))) ⁻¹'
        projectedBlock f Z Reg τ B C) =
      (localTotalHomeomorph f Z Reg τ B hReg) ⁻¹' regularSheetSet f (transportedSet τ B) C := by
    ext z
    change (projectedRestriction f Z Reg τ z.val ∈ B ∧ z.val.val ∈ C) ↔ z.val.val ∈ C
    exact ⟨fun h => h.2, fun h => ⟨z.property, h⟩⟩
  rw [he]
  exact hC.preimage (localTotalHomeomorph f Z Reg τ B hReg).continuous

theorem projectedBlock_pathConnectedSpace (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ)
    (B : Set ℂ) (C : Set E) (hReg : transportedSet τ B ⊆ Reg)
    [PathConnectedSpace (regularSheetSet f (transportedSet τ B) C)] :
    PathConnectedSpace (projectedBlock f Z Reg τ B C) :=
  (localBlockHomeomorph f Z Reg τ B C hReg).symm.pathConnectedSpace

def originalBasePoint {Z : Set ℂ} (τ : Z ≃ₜ ℂ) (B : Set ℂ) (x : B) : transportedSet τ B :=
  ⟨(τ.symm x.val).val, τ.symm x.val, by simpa only [mem_preimage, τ.apply_symm_apply] using x.property, rfl⟩

def localBlockFiberEquiv (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ) (B : Set ℂ)
    (C : Set E) (hReg : transportedSet τ B ⊆ Reg) (x : B) :
    ((fun z : projectedBlock f Z Reg τ B C => projectedRestriction f Z Reg τ z.val) ⁻¹' {x.val}) ≃
      (sheetMap f (transportedSet τ B) C ⁻¹' {originalBasePoint τ B x}) where
  toFun e := by
    refine ⟨localBlockHomeomorph f Z Reg τ B C hReg e.val, ?_⟩
    apply Subtype.ext
    change f e.val.val.val = (τ.symm x.val).val
    have he := congrArg (fun y : ℂ => (τ.symm y).val) e.property
    simpa only [projectedRestriction, τ.symm_apply_apply] using he
  invFun e := by
    let z := (localBlockHomeomorph f Z Reg τ B C hReg).symm e.val
    refine ⟨z, ?_⟩
    have he := congrArg Subtype.val e.property
    change f z.val.val = (τ.symm x.val).val at he
    change τ ⟨f z.val.val, z.val.property.1⟩ = x.val
    have heZ : (⟨f z.val.val, z.val.property.1⟩ : Z) = τ.symm x.val := Subtype.ext he
    exact (congrArg τ heZ).trans (τ.apply_symm_apply x.val)
  left_inv e := Subtype.ext ((localBlockHomeomorph f Z Reg τ B C hReg).symm_apply_apply e.val)
  right_inv e := Subtype.ext ((localBlockHomeomorph f Z Reg τ B C hReg).apply_symm_apply e.val)

theorem projectedBlock_fiber_card (f : E → ℂ) (Z Reg : Set ℂ) (τ : Z ≃ₜ ℂ)
    (B : Set ℂ) (C : Set E) (hReg : transportedSet τ B ⊆ Reg) (x : B) :
    Nat.card ((fun z : projectedBlock f Z Reg τ B C => projectedRestriction f Z Reg τ z.val) ⁻¹' {x.val}) =
      Nat.card (sheetMap f (transportedSet τ B) C ⁻¹' {originalBasePoint τ B x}) :=
  Nat.card_congr (localBlockFiberEquiv f Z Reg τ B C hReg x)

end NLATransportedLocalBlockTools

end

/-! Constructed fixed slit-strip atlas supplies actual component projection-fiber charge bounds. -/

noncomputable section

namespace NLAFixedAtlasComponentCount

open Set Topology Equiv
open NLACoverTransition NLACoverTransition.CoverChart NLAActualAtlasChargeBound
open NLAPuncturedAtlasTransitivity NLASlitPlane NLASlitStripCover
open NLAChartLocalFiberTools NLAEquivariantCycles
open NLAClopenOrbitGluing
open scoped BigOperators Classical

theorem fixed_atlas_transition_dichotomy {E : Type*} [TopologicalSpace E]
    (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (b : Punctured C)
    (hb : b.val ∈ slitPlane C) (c : C)
    (x : (slitPlane C ∩ strip c.val ε : Set ℂ)) :
    (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
        lowerTransition C hC ε hε hSep f hf b hb c ∨
      (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
        upperTransition C hC ε hε hSep f hf b hb c := by
  let : DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  have hSides : x.val ∈ lowerSide c.val ε ∪ upperSide c.val ε := by
    rw [← slit_strip_intersection C ε hε hSep c.val c.property]
    exact x.property
  rcases hSides with hLower | hUpper
  · left
    exact (slitChart C hC f hf b hb).transitionEquiv_constant
      (stripChart C hC ε hε hSep f hf c)
      (Subtype.val ⁻¹' lowerSide c.val ε) (lowerOverlap_preconnected C ε hε hSep c)
      x hLower (lowerOverlap C ε hε hSep c) (lowerValue_mem c.val ε hε)
  · right
    exact (slitChart C hC f hf b hb).transitionEquiv_constant
      (stripChart C hC ε hε hSep f hf c)
      (Subtype.val ⁻¹' upperSide c.val ε) (upperOverlap_preconnected C ε hε hSep c)
      x hUpper (upperOverlap C ε hε hSep c) (upperValue_mem c.val ε hε)

/-- Both component bounds for the actual constructed atlas. The counted
degrees are actual component projection-fiber cardinalities, not chart labels
or supplied degree witnesses. -/
theorem fixed_atlas_component_charge_bounds {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    (C : Set ℂ) (hC : C.Finite) [Fintype C]
    (ε : ℝ) (hε : 0 < ε) (hSep : heightsSeparated C ε)
    (f : E → Punctured C) (hf : IsCoveringMap f) (b : Punctured C)
    (hb : b.val ∈ slitPlane C) [Fintype (f ⁻¹' {b})]
    (S : ι → Set E) [∀ c, PreconnectedSpace (S c)]
    (hClopen : ∀ c, IsClopen (S c)) (hExhaust : ∀ z : E, ∃ c, z ∈ S c)
    (hDisjoint : ∀ c d, c ≠ d → Disjoint (S c) (S d))
    (hPositive : ∀ c, ∃ z : E, f z = b ∧ z ∈ S c) :
    (∑ c, (Nat.card ((fun z : S c => (f z.val).val) ⁻¹' {b.val}) - 1)) ≤
        ∑ k : C, cycleCharge (cutTransition C hC ε hε hSep f hf b hb k) ∧
      (∑ c, if 2 ≤ Nat.card ((fun z : S c => (f z.val).val) ⁻¹' {b.val})
        then Nat.card ((fun z : S c => (f z.val).val) ⁻¹' {b.val}) else 0) ≤
        2 * ∑ k : C, cycleCharge (cutTransition C hC ε hε hSep f hf b hb k) := by
  let : DiscreteTopology (f ⁻¹' {b}) := (hf b).discreteTopology_fiber
  let : ∀ c : C, DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    fun c => (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  let := finite_slitDomain_simplyConnected C hC
  let : ∀ c : C, ContractibleSpace (strip c.val ε) := fun c => strip_contractible c.val ε hε
  let χ := slitChart C hC f hf b hb
  let ψ := fun c : C => stripChart C hC ε hε hSep f hf c
  have hCover : ∀ z : E, projection f z ∈ slitPlane C ∨ ∃ c : C, projection f z ∈ strip c.val ε := by
    intro z
    have h : projection f z ∈ slitPlane C ∪ ⋃ c ∈ C, strip c ε := by
      rw [← slit_strip_cover C ε hε hSep]
      exact (f z).property
    rcases h with hz | hz
    · exact Or.inl hz
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hcC, hcStrip⟩ := Set.mem_iUnion.mp hc
      exact Or.inr ⟨⟨c, hcC⟩, hcStrip⟩
  have hPatchDisjoint : ∀ c d : C, c ≠ d → Disjoint (strip c.val ε) (strip d.val ε) := by
    intro c d hcd
    exact strip_pairwise_disjoint C ε hSep c.val d.val c.property d.property
      (fun he => hcd (Subtype.ext he))
  have hPos : ∀ c, ∃ i, i ∈ chartBlockLabels χ ⟨b.val, hb⟩ (S c) := by
    intro c
    obtain ⟨z, hz, hzc⟩ := hPositive c
    let e : (fun z : S c => projection f z.val) ⁻¹' {b.val} :=
      ⟨⟨z, hzc⟩, congrArg Subtype.val hz⟩
    let i := (chartBlockFiberEquiv χ ⟨b.val, hb⟩ (S c)).symm e
    exact ⟨i.val, i.property⟩
  have h := actual_atlas_component_charge_bounds (projection_continuous f hf)
    (fun c : C => strip c.val ε) χ ψ
    (lowerOverlap C ε hε hSep) (upperOverlap C ε hε hSep) ⟨b.val, hb⟩
    (finite_slitPlane_open C hC) (fun c => strip_open c.val ε) hPatchDisjoint hCover
    (fixed_atlas_transition_dichotomy C hC ε hε hSep f hf b hb)
    S hClopen (fun z _ => hExhaust z) hDisjoint hPos
  simpa only [χ, ψ, atlasTransitionGenerators, cutTransition, lowerTransition, upperTransition,
    bridgePermutation, transitionRatio, chartBlock_card_eq_fiber, projection] using h

end NLAFixedAtlasComponentCount

end

/-! Actual small-ball overlap samples and fixed canonical cut transitions agree by connected-side constancy. -/

noncomputable section

namespace NLALocalFixedAtlasGeometry

open Set Topology NLASlitPlane NLASlitStripCover NLALocalSlitDisk
  NLAPuncturedAtlasTransitivity NLACoverTransition NLACoverTransition.CoverChart

variable {E : Type*} [TopologicalSpace E]

def localBase (c : ℂ) (r : ℝ) : Set ℂ := Metric.ball c r \ {c}

theorem slit_localBase_eq (C : Set ℂ) (c : C) (r : ℝ) :
    slitPlane C ∩ localBase c.val r = Metric.ball c.val r ∩ slitPlane C := by
  ext z
  constructor
  · intro hz; exact ⟨hz.2.1, hz.1⟩
  · intro hz
    refine ⟨hz.2, hz.1, ?_⟩
    intro he
    have hez := Set.mem_singleton_iff.mp he
    subst z
    exact (lt_irrefl _) (hz.2 c.val c.property rfl)

theorem strip_localBase_eq (c : ℂ) (ε r : ℝ) :
    strip c ε ∩ localBase c r = strip c ε ∩ Metric.ball c r := by
  ext z
  constructor
  · intro hz; exact ⟨hz.1, hz.2.1⟩
  · intro hz
    refine ⟨hz.1, hz.2, ?_⟩
    intro he
    have hez := Set.mem_singleton_iff.mp he
    subst z
    exact (lt_irrefl _) hz.1.1

theorem slit_localBase_pathConnected (C : Set ℂ) (ε r : ℝ) (hε : 0 < ε)
    (hr : 0 < r) (hrε : r ≤ ε) (hSep : heightsSeparated C ε) (c : C) :
    IsPathConnected (slitPlane C ∩ localBase c.val r) := by
  rw [slit_localBase_eq]
  letI := small_ball_global_slit_contractible C ε r hε hr hrε hSep c.val c.property
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem strip_localBase_pathConnected (c : ℂ) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    IsPathConnected (strip c ε ∩ localBase c r) := by
  rw [strip_localBase_eq]
  letI := strip_ball_contractible c ε r hε hr
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem localBase_subset_complement (C : Set ℂ) (ε r : ℝ) (hrε : r ≤ ε)
    (hSep : heightsSeparated C ε) (c : C) : localBase c.val r ⊆ Cᶜ := by
  intro z hz hzc
  have hne : c.val ≠ z := by
    intro he
    exact hz.2 (Set.mem_singleton_iff.mpr he.symm)
  have hGap := hSep c.val c.property z hzc hne
  have hNorm : ‖z - c.val‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
  have hCoordinate : |c.val.im - z.im| ≤ ‖z - c.val‖ := by
    simpa only [Complex.sub_im, abs_sub_comm] using Complex.abs_im_le_norm (z - c.val)
  linarith [norm_nonneg (z - c.val)]

theorem localBase_covered (C : Set ℂ) (ε r : ℝ) (hε : 0 < ε)
    (hrε : r ≤ ε) (hSep : heightsSeparated C ε) (c : C) :
    localBase c.val r ⊆ slitPlane C ∪ strip c.val ε := by
  intro z hz
  have hNorm : ‖z - c.val‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
  by_cases hRe : c.val.re < z.re
  · right
    have hCoordinate : |z.im - c.val.im| ≤ ‖z - c.val‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - c.val)
    have hIm : |z.im - c.val.im| < ε := hCoordinate.trans_lt (hNorm.trans_le hrε)
    exact ⟨hRe, by linarith [(abs_lt.mp hIm).1], by linarith [(abs_lt.mp hIm).2]⟩
  · left
    have hOwn : z ∈ oneSlitDisk c.val r := by
      refine ⟨hz.1, ?_⟩
      intro d hd hIm
      have hdEq := Set.mem_singleton_iff.mp hd
      subst d
      have hReNe : z.re ≠ c.val.re := by
        intro he
        exact hz.2 (Set.mem_singleton_iff.mpr (Complex.ext he hIm))
      exact lt_of_le_of_ne (le_of_not_gt hRe) hReNe
    rw [← small_ball_slit_eq C ε r hε hrε hSep c.val c.property] at hOwn
    exact hOwn.2

theorem lower_transition_at_lower (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C)
    (a : (slitPlane C ∩ strip c.val ε : Set ℂ)) (ha : a.val ∈ lowerSide c.val ε) :
    (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) a =
      lowerTransition C hC ε hε hSep f hf b hb c := by
  letI : DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  exact (slitChart C hC f hf b hb).transitionEquiv_constant (stripChart C hC ε hε hSep f hf c)
    (Subtype.val ⁻¹' lowerSide c.val ε) (lowerOverlap_preconnected C ε hε hSep c)
    a ha (lowerOverlap C ε hε hSep c) (lowerValue_mem c.val ε hε)

theorem upper_transition_at_upper (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C)
    (d : (slitPlane C ∩ strip c.val ε : Set ℂ)) (hd : d.val ∈ upperSide c.val ε) :
    (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) d =
      upperTransition C hC ε hε hSep f hf b hb c := by
  letI : DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  exact (slitChart C hC f hf b hb).transitionEquiv_constant (stripChart C hC ε hε hSep f hf c)
    (Subtype.val ⁻¹' upperSide c.val ε) (upperOverlap_preconnected C ε hε hSep c)
    d hd (upperOverlap C ε hε hSep c) (upperValue_mem c.val ε hε)

theorem local_transitionRatio_eq_cutTransition (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C)
    (a d : (slitPlane C ∩ strip c.val ε : Set ℂ))
    (ha : a.val ∈ lowerSide c.val ε) (hd : d.val ∈ upperSide c.val ε) :
    (slitChart C hC f hf b hb).transitionRatio (stripChart C hC ε hε hSep f hf c) d a =
      cutTransition C hC ε hε hSep f hf b hb c := by
  rw [CoverChart.transitionRatio, lower_transition_at_lower C hC ε hε hSep f hf b hb c a ha,
    upper_transition_at_upper C hC ε hε hSep f hf b hb c d hd]
  rfl

theorem overlap_transition_dichotomy (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C)
    (a d : (slitPlane C ∩ strip c.val ε : Set ℂ))
    (ha : a.val ∈ lowerSide c.val ε) (hd : d.val ∈ upperSide c.val ε)
    (x : (slitPlane C ∩ strip c.val ε : Set ℂ)) :
    (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
      (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) a ∨
    (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
      (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) d := by
  letI : DiscreteTopology (f ⁻¹' {stripCenter C ε hε hSep c}) :=
    (hf (stripCenter C ε hε hSep c)).discreteTopology_fiber
  have hSides : x.val ∈ lowerSide c.val ε ∪ upperSide c.val ε := by
    rw [← slit_strip_intersection C ε hε hSep c.val c.property]
    exact x.property
  rcases hSides with hL | hU
  · left
    exact (slitChart C hC f hf b hb).transitionEquiv_constant (stripChart C hC ε hε hSep f hf c)
      (Subtype.val ⁻¹' lowerSide c.val ε) (lowerOverlap_preconnected C ε hε hSep c) x hL a ha
  · right
    exact (slitChart C hC f hf b hb).transitionEquiv_constant (stripChart C hC ε hε hSep f hf c)
      (Subtype.val ⁻¹' upperSide c.val ε) (upperOverlap_preconnected C ε hε hSep c) x hU d hd


/-- Small-ball overlap samples give the same fixed global cut transition.
Canonical sample points need not themselves lie in this small ball. -/
theorem exists_local_fixed_atlas_data (C : Set ℂ) (hC : C.Finite) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated C ε) (f : E → Punctured C) (hf : IsCoveringMap f)
    (b : Punctured C) (hb : b.val ∈ slitPlane C) (c : C)
    (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    ∃ a d : (slitPlane C ∩ strip c.val ε : Set ℂ),
      a.val ∈ lowerSide c.val ε ∧ d.val ∈ upperSide c.val ε ∧
      a.val ∈ localBase c.val r ∧ d.val ∈ localBase c.val r ∧
      IsPathConnected (slitPlane C ∩ localBase c.val r) ∧
      IsPathConnected (strip c.val ε ∩ localBase c.val r) ∧
      localBase c.val r ⊆ Cᶜ ∧ localBase c.val r ⊆ slitPlane C ∪ strip c.val ε ∧
      (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) a =
        lowerTransition C hC ε hε hSep f hf b hb c ∧
      (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) d =
        upperTransition C hC ε hε hSep f hf b hb c ∧
      (slitChart C hC f hf b hb).transitionRatio (stripChart C hC ε hε hSep f hf c) d a =
        cutTransition C hC ε hε hSep f hf b hb c ∧
      ∀ x : (slitPlane C ∩ strip c.val ε : Set ℂ),
        (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
          (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) a ∨
        (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) x =
          (slitChart C hC f hf b hb).transitionEquiv (stripChart C hC ε hε hSep f hf c) d := by
  obtain ⟨a, ha, haBall⟩ := lowerSide_ball_nonempty c.val ε r hr hrε
  obtain ⟨d, hd, hdBall⟩ := upperSide_ball_nonempty c.val ε r hr hrε
  have haOverlap : a ∈ slitPlane C ∩ strip c.val ε := by
    rw [slit_strip_intersection C ε hε hSep c.val c.property]
    exact Or.inl ha
  have hdOverlap : d ∈ slitPlane C ∩ strip c.val ε := by
    rw [slit_strip_intersection C ε hε hSep c.val c.property]
    exact Or.inr hd
  let a₀ : (slitPlane C ∩ strip c.val ε : Set ℂ) := ⟨a, haOverlap⟩
  let d₀ : (slitPlane C ∩ strip c.val ε : Set ℂ) := ⟨d, hdOverlap⟩
  have haLocal : a₀.val ∈ localBase c.val r := by
    refine ⟨haBall, ?_⟩
    intro he
    have hez := Set.mem_singleton_iff.mp he
    change a = c.val at hez
    have hRe := ha.1
    rw [hez] at hRe
    exact (lt_irrefl _) hRe
  have hdLocal : d₀.val ∈ localBase c.val r := by
    refine ⟨hdBall, ?_⟩
    intro he
    have hez := Set.mem_singleton_iff.mp he
    change d = c.val at hez
    have hRe := hd.1
    rw [hez] at hRe
    exact (lt_irrefl _) hRe
  exact ⟨a₀, d₀, ha, hd, haLocal, hdLocal,
    slit_localBase_pathConnected C ε r hε hr hrε hSep c,
    strip_localBase_pathConnected c.val ε r hε hr,
    localBase_subset_complement C ε r hrε hSep c,
    localBase_covered C ε r hε hrε hSep c,
    lower_transition_at_lower C hC ε hε hSep f hf b hb c a₀ ha,
    upper_transition_at_upper C hC ε hε hSep f hf b hb c d₀ hd,
    local_transitionRatio_eq_cutTransition C hC ε hε hSep f hf b hb c a₀ d₀ ha hd,
    overlap_transition_dichotomy C hC ε hε hSep f hf b hb c a₀ d₀ ha hd⟩

end NLALocalFixedAtlasGeometry

end

/-! Moving and twice stationary polynomial multiplicities share one actual full closed-outer discriminant budget. -/

noncomputable section

namespace NLAPolynomialJointDiskCount

open Polynomial NLAPolynomialDiskCount
open scoped BigOperators Classical

/-- Express the scaled inner count on one common outer zero support. This
identity permits several contributions to share a single multiplicity budget. -/
theorem scaled_open_count_eq_outer_support_sum (p g : Polynomial ℂ)
    (hp : p ≠ 0) (hg : g ≠ 0) (m : ℕ) (R S : ℝ) (hRS : R ≤ S)
    (hOrder : ∀ t : ℂ, m * p.rootMultiplicity t ≤ g.rootMultiplicity t) :
    m * openRootCount p R =
      ∑ t ∈ g.roots.toFinset.filter (fun t => ‖t‖ ≤ S),
        if ‖t‖ < R then m * p.rootMultiplicity t else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  have hmPos : 0 < m := Nat.pos_of_ne_zero hm
  let A := p.roots.toFinset.filter (fun t => ‖t‖ < R)
  let B := g.roots.toFinset.filter (fun t => ‖t‖ ≤ S)
  have hSub : A ⊆ B := by
    intro t ht
    obtain ⟨htRoot, htNorm⟩ := Finset.mem_filter.mp ht
    have hRoot : p.IsRoot t := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp htRoot)
    have hPos : 0 < g.rootMultiplicity t :=
      (Nat.mul_pos hmPos ((Polynomial.rootMultiplicity_pos hp).mpr hRoot)).trans_le (hOrder t)
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr ((Polynomial.rootMultiplicity_pos hg).mp hPos)),
        htNorm.le.trans hRS⟩
  change m * (∑ t ∈ A, p.rootMultiplicity t) =
    ∑ t ∈ B, if ‖t‖ < R then m * p.rootMultiplicity t else 0
  rw [Finset.mul_sum]
  calc
    (∑ t ∈ A, m * p.rootMultiplicity t) =
        ∑ t ∈ A, if ‖t‖ < R then m * p.rootMultiplicity t else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (ite_eq_left (Finset.mem_filter.mp ht).2).symm
    _ = ∑ t ∈ B, if ‖t‖ < R then m * p.rootMultiplicity t else 0 := by
      apply Finset.sum_subset hSub
      intro t ht hNot
      by_cases hNorm : ‖t‖ < R
      · have hNotRoot : ¬ p.IsRoot t := by
          intro hRoot
          exact hNot (Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hRoot), hNorm⟩)
        rw [ite_eq_left hNorm, Polynomial.rootMultiplicity_eq_zero hNotRoot, mul_zero]
      · exact ite_eq_right hNorm

/-- Add the two actual order contributions before comparing to the full
polynomial. The full zero budget is used once. -/
theorem joint_open_counts_le_full_closed_count (p q g : Polynomial ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0) (a b : ℕ) (R S : ℝ) (hRS : R ≤ S)
    (hOrder : ∀ t : ℂ,
      a * p.rootMultiplicity t + b * q.rootMultiplicity t ≤ g.rootMultiplicity t) :
    a * openRootCount p R + b * openRootCount q R ≤ closedRootCount g S := by
  have hP : ∀ t : ℂ, a * p.rootMultiplicity t ≤ g.rootMultiplicity t := by
    intro t
    exact (Nat.le_add_right _ _).trans (hOrder t)
  have hQ : ∀ t : ℂ, b * q.rootMultiplicity t ≤ g.rootMultiplicity t := by
    intro t
    have h := hOrder t
    omega
  rw [scaled_open_count_eq_outer_support_sum p g hp hg a R S hRS hP,
    scaled_open_count_eq_outer_support_sum q g hq hg b R S hRS hQ,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hNorm : ‖t‖ < R
  · simpa only [ite_eq_left hNorm] using hOrder t
  · simp [hNorm]

open NLAGcdPencilReduction NLAPencilCollisionMultiplicity

/-- The actual full-pencil order identity pays the moving and squared
stationary contributions jointly, including collisions at the same parameter. -/
theorem moving_plus_twice_stationary_counts_le_full (p q g : Polynomial ℂ) (hp : p.Monic)
    (hSimple : p.Separable) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (R S : ℝ) (hRS : R ≤ S) :
    openRootCount (reducedMovingDiscriminant p q) R +
      2 * openRootCount (reducedStationaryResultant p q) R ≤ closedRootCount g S := by
  have hg := actual_discriminant_polynomial_ne_zero p q g hp hSimple hdeg hG
  have hFactor := reduced_discriminant_factorization p q g hp hq hdeg hG
  have hM : reducedMovingDiscriminant p q ≠ 0 := by
    intro hz
    apply hg
    rw [hFactor, hz]
    ring
  have hS : reducedStationaryResultant p q ≠ 0 := by
    intro hz
    apply hg
    rw [hFactor, hz]
    ring
  have hJoint := joint_open_counts_le_full_closed_count
    (reducedMovingDiscriminant p q) (reducedStationaryResultant p q) g
    hM hS hg 1 2 R S hRS (by
      intro t
      simpa only [one_mul,
        reducedMovingDiscriminant_rootMultiplicity p q hp hq hdeg,
        reducedStationaryResultant_rootMultiplicity p q hp.ne_zero hq,
        actual_discriminant_rootMultiplicity p q g hp hSimple hq hdeg hG] using
        Nat.le_refl (movingCriticalContribution p q t + 2 * stationaryCollisionContribution p q t))
  simpa only [one_mul] using hJoint

end NLAPolynomialJointDiskCount

end

/-! Actual stationary spatial-point counts combine with moving ramification in one full discriminant budget. -/

noncomputable section

namespace NLAJointCollisionBudget

open Polynomial NLAGcdPencilReduction NLAPencilCollisionMultiplicity
open NLAStationaryParameterCount NLAPolynomialDiskCount NLAPolynomialJointDiskCount
open scoped Classical

/-- Count actual spatial stationary roots through their actual parameter
values, with multiplicities retained when values coincide. -/
theorem stationary_points_le_reduced_stationary_open_count
    (p q : Polynomial ℂ) (hp : p ≠ 0) (hq : q ≠ 0) (R : ℝ) :
    ((stationaryFactor p q).roots.toFinset.filter (fun w =>
      (movingDenominator p q).eval w ≠ 0 ∧
      ‖(movingNumerator p q).eval w / (movingDenominator p q).eval w‖ < R)).card ≤
      openRootCount (reducedStationaryResultant p q) R := by
  have hCount := stationary_points_le_parameter_zeros
    (stationaryFactor p q) (movingNumerator p q) (movingDenominator p q)
    (stationaryFactor_ne_zero p q hp) (reduced_pair_coprime p q hq) R
  rw [← reducedStationaryResultant_eq_criticalValuePolynomial p q hp] at hCount
  exact hCount

/-- A single full-discriminant budget pays both moving ramification and
twice the number of captured distinct stationary points. -/
theorem moving_open_plus_twice_stationary_points_le_full
    (p q g : Polynomial ℂ) (hp : p.Monic) (hSimple : p.Separable)
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (R S : ℝ) (hRS : R ≤ S) :
    openRootCount (reducedMovingDiscriminant p q) R +
      2 * ((stationaryFactor p q).roots.toFinset.filter (fun w =>
        (movingDenominator p q).eval w ≠ 0 ∧
        ‖(movingNumerator p q).eval w / (movingDenominator p q).eval w‖ < R)).card ≤
      closedRootCount g S := by
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (stationary_points_le_reduced_stationary_open_count p q hp.ne_zero hq R)) _).trans
      (moving_plus_twice_stationary_counts_le_full p q g hp hSimple hq hdeg hG R S hRS)

/-- Final arithmetic assembly for independently derived component counts.
The higher-degree and degree-one hypotheses still have to be established
for the actual marked indices; neither is assumed to be a full zero count. -/
theorem marked_count_le_twice_full_of_component_estimates
    (p q g : Polynomial ℂ) (hp : p.Monic) (hSimple : p.Separable)
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hG : ∀ t : ℂ, g.eval t = (p - C t * q).discr) (R S : ℝ) (hRS : R ≤ S)
    (higher one : ℕ)
    (hHigher : higher ≤ 2 * openRootCount (reducedMovingDiscriminant p q) R)
    (hOne : one ≤ ((stationaryFactor p q).roots.toFinset.filter (fun w =>
      (movingDenominator p q).eval w ≠ 0 ∧
      ‖(movingNumerator p q).eval w / (movingDenominator p q).eval w‖ < R)).card) :
    higher + one ≤ 2 * closedRootCount g S := by
  have hBudget := moving_open_plus_twice_stationary_points_le_full
    p q g hp hSimple hq hdeg hG R S hRS
  omega

end NLAJointCollisionBudget

end

/-! Injective selected points in large actual fibers and exact positive-degree one-higher partition. -/

noncomputable section

namespace NLAFiberDegreePartition

open Function Set
open scoped BigOperators Classical

/-- The actual points whose fiber has at least two elements are exactly
the disjoint union of those actual fibers. -/
def largeFiberEquiv {A J : Type*} (f : A → J) :
    {a : A | 2 ≤ Nat.card (f ⁻¹' {f a})} ≃
      Σ c : {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}, f ⁻¹' {c.val} where
  toFun a := ⟨⟨f a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  invFun a := ⟨a.2.val, by
    change 2 ≤ Nat.card (f ⁻¹' {f a.2.val})
    rw [show f a.2.val = a.1.val from a.2.property]
    exact a.1.property⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨⟨j, hj⟩, ⟨a, ha⟩⟩
    dsimp only
    cases ha
    rfl

/-- Any injective family of selected points in large actual fibers is
bounded by the sum of the full sizes of those fibers. -/
theorem selected_card_le_sum_large_fibers {I A J : Type*} [Finite I] [Finite A] [Finite J]
    (f : A → J) (a : I → A) (ha : Injective a) (P : I → Prop)
    (hLarge : ∀ i, P i → 2 ≤ Nat.card (f ⁻¹' {f (a i)})) :
    letI := Fintype.ofFinite {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}
    Nat.card {i : I | P i} ≤
      ∑ c : {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}, Nat.card (f ⁻¹' {c.val}) := by
  letI := Fintype.ofFinite {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}
  let b : {i : I | P i} → {z : A | 2 ≤ Nat.card (f ⁻¹' {f z})} :=
    fun i => ⟨a i.val, hLarge i.val i.property⟩
  have hb : Injective b := by
    intro i j h
    exact Subtype.ext (ha (congrArg Subtype.val h))
  calc
    Nat.card {i : I | P i} ≤ Nat.card {z : A | 2 ≤ Nat.card (f ⁻¹' {f z})} :=
      Nat.card_le_card_of_injective b hb
    _ = Nat.card (Σ c : {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}, f ⁻¹' {c.val}) :=
      Nat.card_congr (largeFiberEquiv f)
    _ = ∑ c : {j : J | 2 ≤ Nat.card (f ⁻¹' {j})}, Nat.card (f ⁻¹' {c.val}) :=
      Nat.card_sigma

/-- Every member of a finite family with a positive natural degree lies
in exactly one of the degree-one and higher-degree parts. -/
def positiveDegreeSplit {I : Type*} (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    I ≃ {i : I | d i = 1} ⊕ {i : I | 2 ≤ d i} where
  toFun i := if h : d i = 1 then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by
    change 2 ≤ d i
    have := hd i
    omega⟩
  invFun i := Sum.elim Subtype.val Subtype.val i
  left_inv i := by
    dsimp only
    split <;> rfl
  right_inv i := by
    cases i with
    | inl i =>
      have hi : d i.val = 1 := i.property
      simp [hi]
    | inr i =>
      have hi : 2 ≤ d i.val := i.property
      have hne : d i.val ≠ 1 := by omega
      simp [hne]

theorem card_eq_one_part_add_large_part {I : Type*} [Finite I]
    (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    Nat.card I = Nat.card {i : I | d i = 1} + Nat.card {i : I | 2 ≤ d i} := by
  rw [Nat.card_congr (positiveDegreeSplit d hd), Nat.card_sum]

end NLAFiberDegreePartition

end

/-! Actual full strict marked-index zero-fiber injection, exact degree partition and higher-degree index count. -/

noncomputable section

namespace NLAMarkedIndexPartition

open Set Function Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLAGcdPencilReduction
open NLAActualDegreeOneBranch NLADegreeOneStationaryCount NLAFiniteDiskComponents
open NLAComponentZeroDegree NLAFiberDegreePartition DeterministicSpectralRegularisation
open scoped BigOperators Classical Matrix.Norms.L2Operator

abbrev movingP {n : ℕ} (D : SimpleMatrixPencil n) : Polynomial ℂ :=
  movingNumerator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)

abbrev movingQ {n : ℕ} (D : SimpleMatrixPencil n) : Polynomial ℂ :=
  movingDenominator D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)

def markedIndices {n : ℕ} (D : SimpleMatrixPencil n) (r : ℝ) : Set (Fin n) :=
  {i | 4 * NLASpectralBounds.nearestGap D.eigenvals i <
    r * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖}

def markedDiskPoint {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (i : markedIndices D r) :
    diskPreimage (movingP D) (movingQ D) R :=
  movingOldRootDiskPoint D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v i.val
    (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v i.val r i.property)
    R (hr.trans hrR)

def markedZeroPoint {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (i : markedIndices D r) :
    rationalMap (movingP D) (movingQ D) ⁻¹' {(0 : ℂ)} :=
  ⟨(markedDiskPoint hn D r R hr hrR i).val, by
    change (movingP D).eval (D.eigenvals i.val) / (movingQ D).eval (D.eigenvals i.val) = 0
    rw [matrix_old_root_moving D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v i.val
      (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v i.val r i.property), zero_div]⟩

theorem markedZeroPoint_injective {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    Injective (markedZeroPoint hn D r R hr hrR) := by
  intro i j h
  have he := congrArg (fun z : rationalMap (movingP D) (movingQ D) ⁻¹' {(0 : ℂ)} => z.val.val) h
  exact Subtype.ext (D.hSimple he)

def markedDegree {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (i : markedIndices D r) : ℕ :=
  movingComponentDegree D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v i.val
    (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v i.val r i.property)
    R (hr.trans hrR)

theorem coefficient_ne_zero_of_marked {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r : ℝ) (i : markedIndices D r) : rankOnePencilCoefficient D.B D.u D.v ≠ 0 :=
  matrix_coefficient_ne_zero_of_overlap D.B D.X D.W D.eigenvals D.hXW D.hWX D.hB D.hSimple D.u D.v i.val
    (overlap_ne_zero_of_gap_marked hn D.X D.W D.eigenvals D.hSimple D.u D.v i.val r i.property)

theorem markedDegree_positive {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (i : markedIndices D r) :
    0 < markedDegree hn D r R hr hrR i := by
  have hQ := coefficient_ne_zero_of_marked hn D r i
  exact componentRegularMap_fiber_card_pos (movingP D) (movingQ D)
    (movingDenominator_ne_zero _ _ hQ)
    (matrix_reduced_degree_lt D.B D.u D.v (by omega) hQ)
    (reduced_pair_coprime _ _ hQ) R (markedDiskPoint hn D r R hr hrR i)
    (movingZeroBase D.B D.X D.W D.eigenvals D.hWX D.hB D.hSimple D.u D.v R (hr.trans hrR))

/-- Each marked index has the actual zero-root partition degree of its
actual component, with no arbitrary component label or degree supplied. -/
theorem markedDegree_eq_zero_component_degree {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (i : markedIndices D r) :
    markedDegree hn D r R hr hrR i =
      Nat.card (zeroComponent (movingP D) (movingQ D) R (hr.trans hrR) ⁻¹'
        {zeroComponent (movingP D) (movingQ D) R (hr.trans hrR)
          (markedZeroPoint hn D r R hr hrR i)}) := by
  have hZero := zero_regular_of_separable (movingP D) (movingQ D)
    (movingNumerator_separable _ _ D.B.charpoly_monic.ne_zero
      ((charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple))
  exact (component_degree_eq_cover_fiber_card (movingP D) (movingQ D) R (hr.trans hrR)
    hZero (markedDiskPoint hn D r R hr hrR i)).symm

def onePartEquiv {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    {i : markedIndices D r | markedDegree hn D r R hr hrR i = 1} ≃
      markedDegreeOneIndices hn D r R hr hrR where
  toFun i := ⟨i.val.val, ⟨i.val.property, i.property⟩⟩
  invFun i := ⟨⟨i.val, i.property.choose⟩, i.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

def markedHigherIndices {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) : Set (markedIndices D r) :=
  {i | 2 ≤ markedDegree hn D r R hr hrR i}

theorem marked_count_eq_one_add_higher {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    Nat.card (markedIndices D r) = Nat.card (markedDegreeOneIndices hn D r R hr hrR) +
      Nat.card (markedHigherIndices hn D r R hr hrR) := by
  have h := card_eq_one_part_add_large_part (markedDegree hn D r R hr hrR)
    (markedDegree_positive hn D r R hr hrR)
  rw [Nat.card_congr (onePartEquiv hn D r R hr hrR)] at h
  exact h

def largeComponentDegreeSum {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (R : ℝ) (hR : 0 < R) (hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0) : ℕ := by
  have hZero := zero_regular_of_separable (movingP D) (movingQ D)
    (movingNumerator_separable _ _ D.B.charpoly_monic.ne_zero
      ((charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple))
  letI := finite_disk_components (movingP D) (movingQ D) (movingDenominator_ne_zero _ _ hQ)
    (matrix_reduced_degree_lt D.B D.u D.v (by omega) hQ) (reduced_pair_coprime _ _ hQ) R hR hZero
  letI := Fintype.ofFinite {c : ConnectedComponents (diskPreimage (movingP D) (movingQ D) R) |
    2 ≤ Nat.card (zeroComponent (movingP D) (movingQ D) R hR ⁻¹' {c})}
  exact ∑ c : {c : ConnectedComponents (diskPreimage (movingP D) (movingQ D) R) |
    2 ≤ Nat.card (zeroComponent (movingP D) (movingQ D) R hR ⁻¹' {c})},
    Nat.card (zeroComponent (movingP D) (movingQ D) R hR ⁻¹' {c.val})

/-- Count higher-degree marked indices by the full actual large-component
degrees. Several marked indices in one component are counted as distinct
zero-fiber points, not incorrectly injected into the component set. -/
theorem marked_higher_count_le_large_component_degrees {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0) :
    Nat.card (markedHigherIndices hn D r R hr hrR) ≤
      largeComponentDegreeSum hn D R (hr.trans hrR) hQ := by
  have hDeg := matrix_reduced_degree_lt D.B D.u D.v (by omega) hQ
  have hZero := zero_regular_of_separable (movingP D) (movingQ D)
    (movingNumerator_separable _ _ D.B.charpoly_monic.ne_zero
      ((charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple))
  letI := (rationalMap_finite_fibers (movingP D) (movingQ D) hDeg 0).to_subtype
  letI := finite_disk_components (movingP D) (movingQ D) (movingDenominator_ne_zero _ _ hQ)
    hDeg (reduced_pair_coprime _ _ hQ) R (hr.trans hrR) hZero
  exact selected_card_le_sum_large_fibers
    (zeroComponent (movingP D) (movingQ D) R (hr.trans hrR))
    (markedZeroPoint hn D r R hr hrR) (markedZeroPoint_injective hn D r R hr hrR)
    (fun i => 2 ≤ markedDegree hn D r R hr hrR i) (by
      intro i hi
      rw [← markedDegree_eq_zero_component_degree hn D r R hr hrR i]
      exact hi)

theorem no_marked_indices_of_coefficient_zero {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r : ℝ) (hQ : rankOnePencilCoefficient D.B D.u D.v = 0) :
    Nat.card (markedIndices D r) = 0 := by
  letI : IsEmpty (markedIndices D r) := ⟨fun i => coefficient_ne_zero_of_marked hn D r i hQ⟩
  exact Nat.card_of_isEmpty

end NLAMarkedIndexPartition

end

/-! Exact closed polynomial multiplicity counts equal analytic divisor sums and supply all-radius Jensen premises. -/

noncomputable section

namespace NLAPolynomialDivisorCount

open Polynomial Metric MeromorphicOn Real NLALocalRamification NLAPolynomialDiskCount
open NLAJensenLayerCake NLAJensenMaximum
open scoped BigOperators Classical Interval

/-- The polynomial multiplicity count agrees pointwise with the analytic
divisor, including roots on the boundary of the closed disk. -/
theorem divisor_polynomial_closedBall (p : Polynomial ℂ) (hp : p ≠ 0) (R : ℝ) (z : ℂ) :
    divisor (fun w => p.eval w) (closedBall 0 R) z =
      if ‖z‖ ≤ R then (p.rootMultiplicity z : ℤ) else 0 := by
  have hf : AnalyticOnNhd ℂ (fun w => p.eval w) (closedBall 0 R) :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (by intro w hw; trivial)
  by_cases hz : ‖z‖ ≤ R
  · have hzBall : z ∈ closedBall (0 : ℂ) R := by simpa only [mem_closedBall, dist_zero_right] using hz
    rw [hf.meromorphicOn.divisor_apply hzBall, meromorphicOrderAt_polynomial_eval p z hp]
    simp [hz]
  · have hzBall : z ∉ closedBall (0 : ℂ) R := by simpa only [mem_closedBall, dist_zero_right] using hz
    rw [divisor_def]
    simp [hzBall, hz]

theorem sum_divisor_eq_closedRootCount (p : Polynomial ℂ) (hp : p ≠ 0) (R : ℝ) :
    (∑ᶠ z, (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ)) =
      (closedRootCount p R : ℝ) := by
  let T := p.roots.toFinset.filter (fun z => ‖z‖ ≤ R)
  have hSupport : Function.support
      (fun z => (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ)) ⊆ T := by
    intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    by_contra hNot
    have hZero : (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ) = 0 := by
      rw [divisor_polynomial_closedBall p hp R z]
      by_cases hzNorm : ‖z‖ ≤ R
      · have hNotRoot : ¬ p.IsRoot z := by
          intro hRoot
          exact hNot (Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hRoot), hzNorm⟩)
        simp [hzNorm, Polynomial.rootMultiplicity_eq_zero hNotRoot]
      · simp [hzNorm]
    exact hz hZero
  calc
    (∑ᶠ z, (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ)) =
        ∑ z ∈ T, (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ) :=
      finsum_eq_sum_of_support_subset _ hSupport
    _ = (closedRootCount p R : ℝ) := by
      simp only [closedRootCount, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [divisor_polynomial_closedBall p hp R z]
      simp [(Finset.mem_filter.mp hz).2]

theorem half_card_le_divisor_of_card_le_twice_count (p : Polynomial ℂ) (hp : p ≠ 0)
    (R : ℝ) (k : ℕ) (hk : k ≤ 2 * closedRootCount p R) :
    (k : ℝ) / 2 ≤ ∑ᶠ z, (divisor (fun w => p.eval w) (closedBall 0 R) z : ℝ) := by
  rw [sum_divisor_eq_closedRootCount p hp R]
  have h : (k : ℝ) ≤ 2 * (closedRootCount p R : ℝ) := by exact_mod_cast hk
  linarith

/-- The exact finite polynomial counts supply the analytic counting premise
of the previously checked all-radius Jensen theorem. -/
theorem polynomial_mean_growth_of_closed_counts {α : Type*} [Fintype α]
    (p : Polynomial ℂ) (a s : α → ℝ) (h : ℝ) (hh : 0 < h)
    (hs : ∀ i, 0 < s i) (hp0 : p.eval 0 ≠ 0)
    (hCount : ∀ r > 0,
      (Finset.univ.filter (fun i => 4 * s i < r * a i)).card ≤ 2 * closedRootCount p (2 * r)) :
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * a i / (8 * s i))) ≤
      (circleAverage (fun z => Real.log ‖p.eval z‖) 0 h - Real.log ‖p.eval 0‖) / Real.log 2 := by
  have hp : p ≠ 0 := by intro hz; exact hp0 (by simp [hz])
  exact polynomial_half_sum_logTwoPlus_le_meanGrowth_of_collision_counts
    p a s h hh hs hp0 (fun r hr => half_card_le_divisor_of_card_le_twice_count
      p hp (2 * r) _ (hCount r hr))

end NLAPolynomialDivisorCount

end

/-! Injectively indexed finite actual parameter orders are bounded by actual open and closed polynomial root counts. -/

noncomputable section

namespace NLAPolynomialIndexedCount

open Polynomial Function NLAPolynomialDiskCount
open scoped BigOperators Classical

/-- An injectively indexed finite family spends each actual polynomial
root's multiplicity once. Indexed nonroots contribute zero. -/
theorem sum_indexed_orders_le_filtered_root_sum {I : Type*} [Fintype I]
    (g : Polynomial ℂ) (hg : g ≠ 0) (P : ℂ → Prop)
    (t : I → ℂ) (hInjective : Injective t) (hP : ∀ i, P (t i)) :
    (∑ i, g.rootMultiplicity (t i)) ≤
      ∑ z ∈ g.roots.toFinset.filter P, g.rootMultiplicity z := by
  let T := Finset.univ.image t
  have hImage : (∑ z ∈ T, g.rootMultiplicity z) = ∑ i, g.rootMultiplicity (t i) := by
    exact Finset.sum_image (fun i hi j hj he => hInjective he)
  have hFilter : (∑ z ∈ T.filter g.IsRoot, g.rootMultiplicity z) =
      ∑ z ∈ T, g.rootMultiplicity z := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hNot
    have hNotRoot : ¬ g.IsRoot z := by
      intro hRoot
      exact hNot (Finset.mem_filter.mpr ⟨hz, hRoot⟩)
    exact Polynomial.rootMultiplicity_eq_zero hNotRoot
  have hSub : T.filter g.IsRoot ⊆ g.roots.toFinset.filter P := by
    intro z hz
    obtain ⟨hzT, hzRoot⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzT
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hzRoot), hP i⟩
  rw [← hImage, ← hFilter]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun z hz hNot => Nat.zero_le _)

theorem sum_indexed_orders_le_openRootCount {I : Type*} [Fintype I]
    (g : Polynomial ℂ) (hg : g ≠ 0) (t : I → ℂ) (hInjective : Injective t)
    (R : ℝ) (hNorm : ∀ i, ‖t i‖ < R) :
    (∑ i, g.rootMultiplicity (t i)) ≤ openRootCount g R :=
  sum_indexed_orders_le_filtered_root_sum g hg (fun z => ‖z‖ < R) t hInjective hNorm

theorem sum_indexed_orders_le_closedRootCount {I : Type*} [Fintype I]
    (g : Polynomial ℂ) (hg : g ≠ 0) (t : I → ℂ) (hInjective : Injective t)
    (R : ℝ) (hNorm : ∀ i, ‖t i‖ ≤ R) :
    (∑ i, g.rootMultiplicity (t i)) ≤ closedRootCount g R :=
  sum_indexed_orders_le_filtered_root_sum g hg (fun z => ‖z‖ ≤ R) t hInjective hNorm

end NLAPolynomialIndexedCount

end

/-! Kernel-checked exact integer and logarithmic bounds for the source Strassen exponent decimal. -/

noncomputable section

namespace NLANumericComplexityBounds

/-- Exact integer comparison behind the source's decimal Strassen exponent
bound. `norm_num` produces a proof term checked by the kernel. -/
theorem strassen_integer_power_bound : (7 : ℕ) ^ 125 < 2 ^ 351 := by
  set_option exponentiation.threshold 512 in
    norm_num

theorem strassen_log_ratio_bound : Real.log (7 : ℝ) / Real.log 2 < (351 / 125 : ℝ) := by
  have hPow : (7 : ℝ) ^ 125 < 2 ^ 351 := by exact_mod_cast strassen_integer_power_bound
  have hLog := Real.log_lt_log (by positivity : (0 : ℝ) < 7 ^ 125) hPow
  rw [Real.log_pow, Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  have hTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  apply (div_lt_iff₀ hTwo).mpr
  linarith

/-- The source's `(1+log_2 7)/2 < 1.904`, with the decimal represented by
its exact rational value. This proves the number bound, not an algorithm's
operation count. -/
theorem strassen_half_exponent_bound :
    (1 + Real.log (7 : ℝ) / Real.log 2) / 2 < (238 / 125 : ℝ) := by
  have h := strassen_log_ratio_bound
  linarith

end NLANumericComplexityBounds

end

/-! Actual matrix marked-index and Jensen assembly with an explicit remaining actual higher-degree estimate. -/

noncomputable section

namespace NLAMatrixCollisionAssembly

open Polynomial Set Metric Real
open DeterministicSpectralRegularisation NLADegreeOneStationaryCount NLAMarkedIndexPartition
open NLAGcdPencilReduction NLAPencilCollisionMultiplicity NLAPolynomialDiskCount
open NLAJointCollisionBudget NLAJensenLayerCake NLAJensenMaximum NLAPolynomialDivisorCount
open scoped BigOperators Classical Interval Matrix.Norms.L2Operator

theorem marked_card_eq_filter_card {n : ℕ} (D : SimpleMatrixPencil n) (r : ℝ) :
    Nat.card (markedIndices D r) =
      (Finset.univ.filter (fun i => 4 * NLASpectralBounds.nearestGap D.eigenvals i <
        r * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)).card := by
  have hSet : markedIndices D r =
      (↑(Finset.univ.filter (fun i => 4 * NLASpectralBounds.nearestGap D.eigenvals i <
        r * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)) : Set (Fin n)) := by
    ext i
    simp only [markedIndices, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hSet]
  exact Nat.card_eq_finsetCard _

/-- Assemble all actual marked indices once the actual higher-degree
component estimate has been supplied. This explicit remaining premise is
not an assumed full collision count. -/
theorem collision_count_of_actual_higher_component_bound {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hRr : R < 2 * r)
    (hHigher : ∀ hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0,
      largeComponentDegreeSum hn D R (hr.trans hrR) hQ ≤
        2 * openRootCount (reducedMovingDiscriminant D.B.charpoly
          (rankOnePencilCoefficient D.B D.u D.v)) R) :
    Nat.card (markedIndices D r) ≤
      2 * closedRootCount (pencilDiscriminantPolynomial D.B D.u D.v) (2 * r) := by
  by_cases hQ : rankOnePencilCoefficient D.B D.u D.v = 0
  · rw [no_marked_indices_of_coefficient_zero hn D r hQ]
    exact Nat.zero_le _
  have hpSimple : D.B.charpoly.Separable :=
    (charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple
  have hdeg : (rankOnePencilCoefficient D.B D.u D.v).natDegree < D.B.charpoly.natDegree := by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      rankOnePencilCoefficient_natDegree (show 1 ≤ n by omega) D.B D.u D.v
  have hG : ∀ t : ℂ, (pencilDiscriminantPolynomial D.B D.u D.v).eval t =
      (D.B.charpoly - Polynomial.C t * rankOnePencilCoefficient D.B D.u D.v).discr := by
    intro t
    rw [pencilDiscriminantPolynomial_eval (show 1 ≤ n by omega), charpoly_rankOne_affine]
  have hHighCount := (marked_higher_count_le_large_component_degrees hn D r R hr hrR hQ).trans
    (hHigher hQ)
  have hOneCount := marked_degree_one_indices_le_stationary_targets hn D r R hr hrR hRr
  rw [stationaryTargets_card_eq _ _ _
    (stationaryFactor_ne_zero D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)
      D.B.charpoly_monic.ne_zero) R] at hOneCount
  have hBudget := marked_count_le_twice_full_of_component_estimates
    D.B.charpoly (rankOnePencilCoefficient D.B D.u D.v)
    (pencilDiscriminantPolynomial D.B D.u D.v) D.B.charpoly_monic hpSimple hQ hdeg hG
    R (2 * r) hRr.le (Nat.card (markedHigherIndices hn D r R hr hrR))
    (Nat.card (markedDegreeOneIndices hn D r R hr hrR)) hHighCount hOneCount
  have hSplit := marked_count_eq_one_add_higher hn D r R hr hrR
  omega

theorem all_radius_collision_counts_of_actual_higher_bounds {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n)
    (hHigher : ∀ (R : ℝ) (hR : 0 < R) (hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0),
      largeComponentDegreeSum hn D R hR hQ ≤
        2 * openRootCount (reducedMovingDiscriminant D.B.charpoly
          (rankOnePencilCoefficient D.B D.u D.v)) R)
    (r : ℝ) (hr : 0 < r) :
    Nat.card (markedIndices D r) ≤
      2 * closedRootCount (pencilDiscriminantPolynomial D.B D.u D.v) (2 * r) := by
  let R := 3 * r / 2
  have hrR : r < R := by dsimp only [R]; linarith
  have hRr : R < 2 * r := by dsimp only [R]; linarith
  exact collision_count_of_actual_higher_component_bound hn D r R hr hrR hRr
    (fun hQ => hHigher R (hr.trans hrR) hQ)

/-- Both source ascent inequalities follow from the one explicitly remaining
actual higher-degree estimate. The angular mean and maximum are the actual
ones, and neither an analytic branch nor a zero-count oracle is supplied. -/
theorem source_ascent_of_actual_higher_component_bounds {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n)
    (hHigher : ∀ (R : ℝ) (hR : 0 < R) (hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0),
      largeComponentDegreeSum hn D R hR hQ ≤
        2 * openRootCount (reducedMovingDiscriminant D.B.charpoly
          (rankOnePencilCoefficient D.B D.u D.v)) R)
    (h : ℝ) (hh : 0 < h) :
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ /
      (8 * NLASpectralBounds.nearestGap D.eigenvals i))) ≤
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial D.B D.u D.v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2) ∧
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial D.B D.u D.v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2) ≤
      Real.log (circleMaximumNorm (fun z => (pencilDiscriminantPolynomial D.B D.u D.v).eval z) 0 h /
        ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2 := by
  have hpSimple : D.B.charpoly.Separable :=
    (charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple
  have hp0 := pencilDiscriminantPolynomial_zero_ne_zero (show 1 ≤ n by omega) D.B hpSimple D.u D.v
  have hs : ∀ i, 0 < NLASpectralBounds.nearestGap D.eigenvals i := fun i =>
    (NLASpectralBounds.nearestGap_positive_attained_minimum D.eigenvals D.hSimple i
      (NLASpectralBounds.fin_has_other_index hn i)).1
  have hMean := polynomial_mean_growth_of_closed_counts
    (pencilDiscriminantPolynomial D.B D.u D.v)
    (fun i => ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)
    (NLASpectralBounds.nearestGap D.eigenvals) h hh hs hp0 (by
      intro r hr
      rw [← marked_card_eq_filter_card D r]
      exact all_radius_collision_counts_of_actual_higher_bounds hn D hHigher r hr)
  constructor
  · rw [angularMean_log_norm_ratio_base_two
      (fun z => (pencilDiscriminantPolynomial D.B D.u D.v).eval z) 0 h hh
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _).mono (by intro z hz; trivial)) hp0]
    exact hMean
  · exact polynomial_angularMean_base_two_le_log_circleMaximum_ratio _ h hh hp0

end NLAMatrixCollisionAssembly

end

/-! Actual rational fixed cut-transition cycle charge equals actual moving-discriminant multiplicity. -/

noncomputable section

namespace NLARationalCutCharge

open Set Topology Polynomial
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLADiskSlitTransport
open NLARegularDiskComponentPartition NLAPuncturedAtlasTransitivity
open NLACoverTransition NLACoverTransition.CoverChart NLAChartLocalFiberTools
open NLATransportedLocalBlockTools NLAHomeomorphicNeighborhoods NLALocalSheetBlocks
open NLARationalTransportedBlocks NLARegularComponentPartition NLALocalFixedAtlasGeometry
open NLASlitPlane NLASlitStripCover NLAChartBlockCharge NLAActualAtlasChargeBound
open NLAEquivariantCycles
open scoped BigOperators Classical

theorem regularDisk_projection_eq (p q : Polynomial ℂ) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) :
    projection (regularDiskMap p q R τ) =
      projectedRestriction (rationalMap p q) (Metric.ball 0 R) (regularValues p q) τ := rfl

theorem rational_cut_charge_eq_moving_order (p q : Polynomial ℂ) (hp : p.Monic)
    (hq : q ≠ 0) (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) (R : ℝ)
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated (transportedCriticalValues p q R τ) ε)
    (b : Punctured (transportedCriticalValues p q R τ))
    (hb : b.val ∈ slitPlane (transportedCriticalValues p q R τ))
    [Fintype (regularDiskMap p q R τ ⁻¹' {b})]
    (c : transportedCriticalValues p q R τ) :
    cycleCharge (cutTransition (transportedCriticalValues p q R τ)
      (transportedCriticalValues_finite p q R τ) ε hε hSep (regularDiskMap p q R τ)
      (regularDiskMap_covering p q hq hdeg hcop R τ) b hb c) =
      (NLACriticalResultant.movingDiscriminantPolynomial p q).rootMultiplicity
        (τ.symm c.val).val := by
  let C := transportedCriticalValues p q R τ
  rcases c with ⟨w, hw⟩
  obtain ⟨t, rfl⟩ := τ.surjective w
  let c : C := ⟨τ t, hw⟩
  let F := regularDiskMap p q R τ
  have hF : IsCoveringMap F := regularDiskMap_covering p q hq hdeg hcop R τ
  obtain ⟨χ₀, V₀, hData, hAssignment, hCellDisjoint, r₀, hr₀, hBlocks⟩ :=
    exists_regular_canonical_component_partition p q hq hdeg hcop R τ t
  let r := min r₀ ε
  have hr : 0 < r := lt_min hr₀ hε
  obtain ⟨hRange, hExhaust, hCells⟩ := hBlocks r hr (min_le_left r₀ ε)
  let B := localBase c.val r
  have hReg : transportedSet τ B ⊆ regularValues p q := fun z hz => (hRange hz).2
  obtain ⟨a, d, haLower, hdUpper, haB, hdB, hUB, hVB, hBRegular, hBCover,
      hLower, hUpper, hRatio, hTransition⟩ :=
    exists_local_fixed_atlas_data C (transportedCriticalValues_finite p q R τ) ε hε hSep
      F hF b hb c r hr (min_le_right r₀ ε)
  let G := projectedRestriction (rationalMap p q) (Metric.ball 0 R) (regularValues p q) τ
  let χ : CoverChart G (slitPlane C) (F ⁻¹' {b}) :=
    slitChart C (transportedCriticalValues_finite p q R τ) F hF b hb
  let ψ : CoverChart G (strip c.val ε) (F ⁻¹' {stripCenter C ε hε hSep c}) :=
    stripChart C (transportedCriticalValues_finite p q R τ) ε hε hSep F hF c
  let I := rationalMap p q ⁻¹' {t.val}
  let : Fintype I := (rationalMap_finite_fibers p q hdeg t.val).fintype
  let cells : I → Set (PoleFreeDomain q) := fun i => rationalCell p q t.val V₀ i.val
  let S : I → Set (regularDiskTotal p q R) := fun i =>
    projectedBlock (rationalMap p q) (Metric.ball 0 R) (regularValues p q) τ B (cells i)
  let : DiscreteTopology (F ⁻¹' {b}) := (hF b).discreteTopology_fiber
  let : DiscreteTopology (F ⁻¹' {stripCenter C ε hε hSep c}) :=
    (hF (stripCenter C ε hε hSep c)).discreteTopology_fiber
  have hPreconnected : ∀ i, PreconnectedSpace (S i) := fun i => by
    let : PathConnectedSpace (regularSheetSet (rationalMap p q) (transportedSet τ B) (cells i)) :=
      (hCells i).2.2.1
    let : PathConnectedSpace (S i) := projectedBlock_pathConnectedSpace (rationalMap p q) (Metric.ball 0 R)
      (regularValues p q) τ B (cells i) hReg
    infer_instance
  have hClopen : ∀ i,
      IsClopen ((Subtype.val : (G ⁻¹' B) → regularDiskTotal p q R) ⁻¹' S i) := fun i =>
    projectedBlock_relative_clopen (rationalMap p q) (Metric.ball 0 R) (regularValues p q)
      τ B (cells i) hReg (hCells i).1
  have hCover : ∀ i, ∀ z : S i, G z.val ∈ slitPlane C ∨ G z.val ∈ strip c.val ε :=
    fun i z => hBCover z.property.1
  have hTau : ∀ i, ∀ z : S i, ∀ hzU : G z.val ∈ slitPlane C,
      ∀ hzV : G z.val ∈ strip c.val ε,
      χ.transitionEquiv ψ ⟨G z.val, hzU, hzV⟩ = χ.transitionEquiv ψ a ∨
      χ.transitionEquiv ψ ⟨G z.val, hzU, hzV⟩ = χ.transitionEquiv ψ d :=
    fun i z hzU hzV => hTransition ⟨G z.val, hzU, hzV⟩
  have hEx : ∀ z : regularDiskTotal p q R, G z = a.val → ∃ i, z ∈ S i := by
    intro z hz
    have hzB : G z ∈ B := by rw [hz]; exact haB
    have hzD : rationalMap p q z.val ∈ transportedSet τ B :=
      (transported_set_membership τ B ⟨rationalMap p q z.val, z.property.1⟩).mpr hzB
    obtain ⟨i, hi, hUnique⟩ := hExhaust z.val hzD
    exact ⟨i, hzB, hi⟩
  have hDisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (hCellDisjoint i j hij) hzi.2 hzj.2
  have hCharge := @transitionRatio_charge_of_connected_clopen_blocks
    (regularDiskTotal p q R) ℂ (F ⁻¹' {b}) (F ⁻¹' {stripCenter C ε hε hSep c}) I
    _ _ _ _ _ _ _ _ G (slitPlane C) (strip c.val ε) B S hPreconnected
    (show Continuous G from projection_continuous F hF) χ ψ a d haB hdB
    (finite_slitPlane_open C (transportedCriticalValues_finite p q R τ)) (strip_open c.val ε)
    hUB hVB hCover hTau hClopen hEx hDisj
  have hCard : ∀ i : I,
      Nat.card (chartBlockLabels χ ⟨a.val, a.property.1⟩ (S i)) =
        (fiberPolynomial p q t.val).rootMultiplicity i.val.val := by
    intro i
    rw [chartBlock_card_eq_fiber]
    rw [projectedBlock_fiber_card (rationalMap p q) (Metric.ball 0 R) (regularValues p q)
      τ B (cells i) hReg ⟨a.val, haB⟩]
    exact (hCells i).2.2.2.2 (originalBasePoint τ B ⟨a.val, haB⟩)
  change cycleCharge (χ.transitionRatio ψ d a) =
    ∑ i, (Nat.card (chartBlockLabels χ ⟨a.val, a.property.1⟩ (S i)) - 1) at hCharge
  simp_rw [hCard] at hCharge
  change χ.transitionRatio ψ d a =
    cutTransition C (transportedCriticalValues_finite p q R τ) ε hε hSep F hF b hb c at hRatio
  rw [hRatio] at hCharge
  have hdegNat : q.natDegree < p.natDegree := by
    rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hp.ne_zero] at hdeg
    exact_mod_cast hdeg
  have hSum := NLARationalCircleMonodromy.fiber_sum_eq_polynomial_charge p q hdeg hcop t.val
  have hDiscriminant := NLADiscriminantFiberCharge.moving_discriminant_eq_pencil_charge
    p q hp hdegNat hcop t.val
  have hFinal := hCharge.trans (hSum.trans (by
    simpa only [NLARationalCircleMonodromy.fiberMultiplicityCharge, fiberPolynomial] using
      hDiscriminant.symm))
  simpa only [τ.symm_apply_apply] using hFinal

end NLARationalCutCharge

end

/-! Constructed actual rational global higher-degree component sum is bounded by twice the actual moving-discriminant count. -/

noncomputable section

namespace NLARationalHigherDegree

open Set Topology Polynomial Function
open NLAProperRationalMap NLARationalCover NLAComponentMonodromy NLADiskSlitTransport
open NLARegularDiskComponentPartition NLAPuncturedAtlasTransitivity NLASlitPlane NLASlitStripCover
open NLAFixedAtlasComponentCount NLARationalCutCharge NLACriticalResultant
open NLAFiniteDiskComponents NLAPolynomialDiskCount NLAPolynomialIndexedCount
open scoped BigOperators Classical

theorem moving_discriminant_ne_zero (p q : Polynomial ℂ) (hp : p.Monic) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q) :
    movingDiscriminantPolynomial p q ≠ 0 := by
  have hNat : q.natDegree < p.natDegree := by
    rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hp.ne_zero] at hdeg
    exact_mod_cast hdeg
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr
    (inv_ne_zero (discriminantScalar_ne_zero p q hcop)))
    (criticalValuePolynomial_ne_zero p q (NLACriticalResultant.criticalPolynomial p q)
      (NLACriticalResultant.criticalPolynomial_ne_zero p q hNat hcop) hcop)

theorem higher_sum_le_moving_count_of_coordinates (p q : Polynomial ℂ) (hp : p.Monic)
    (hq : q ≠ 0) (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (R : ℝ) (hR : 0 < R) (hZero : (0 : ℂ) ∈ regularValues p q)
    [Fintype (ConnectedComponents (diskPreimage p q R))]
    (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (ε : ℝ) (hε : 0 < ε)
    (hSep : heightsSeparated (transportedCriticalValues p q R τ) ε)
    (b : Punctured (transportedCriticalValues p q R τ))
    (hb : b.val ∈ slitPlane (transportedCriticalValues p q R τ)) :
    (∑ c : ConnectedComponents (diskPreimage p q R),
      if 2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})
      then Nat.card (zeroComponent p q R hR ⁻¹' {c}) else 0) ≤
        2 * openRootCount (movingDiscriminantPolynomial p q) R := by
  let C := transportedCriticalValues p q R τ
  have hC := transportedCriticalValues_finite p q R τ
  let : Fintype C := hC.fintype
  let F := regularDiskMap p q R τ
  have hF : IsCoveringMap F := regularDiskMap_covering p q hq hdeg hcop R τ
  let : Fintype (F ⁻¹' {b}) := (regularDiskMap_finite_fibers p q hdeg R τ b).fintype
  let S := componentBlock p q R
  have hPreconnected : ∀ c, PreconnectedSpace (S c) :=
    componentBlock_preconnected p q hdeg R
  have hPositive : ∀ c, ∃ z : regularDiskTotal p q R, F z = b ∧ z ∈ S c := by
    intro c
    have hPos := componentBlockMap_fiber_card_positive p q hq hdeg hcop R τ c b
    obtain ⟨z⟩ := (Nat.card_pos_iff.mp hPos).1
    exact ⟨z.val.val, z.property, z.val.property⟩
  have hBound := @fixed_atlas_component_charge_bounds
    (regularDiskTotal p q R) (ConnectedComponents (diskPreimage p q R))
    _ _ C hC _ ε hε hSep F hF b hb _ S hPreconnected
    (componentBlock_clopen p q R) (componentBlock_exhaust p q R)
    (componentBlock_disjoint p q R) hPositive
  have hDegree : ∀ c, Nat.card ((fun z : S c => (F z.val).val) ⁻¹' {b.val}) =
      Nat.card (zeroComponent p q R hR ⁻¹' {c}) :=
    fun c => component_projection_fiber_card_eq_zero_degree p q hq hdeg hcop R hR hZero τ c b
  have hCharges : (∑ c : C, NLAEquivariantCycles.cycleCharge
      (cutTransition C hC ε hε hSep F hF b hb c)) =
      ∑ c : C, (movingDiscriminantPolynomial p q).rootMultiplicity (τ.symm c.val).val := by
    apply Finset.sum_congr rfl
    intro c _
    exact rational_cut_charge_eq_moving_order p q hp hq hdeg hcop R τ ε hε hSep b hb c
  have hInjective : Injective (fun c : C => (τ.symm c.val).val) := by
    intro c d h
    apply Subtype.ext
    exact τ.symm.injective (Subtype.ext h)
  have hNorm : ∀ c : C, ‖(τ.symm c.val).val‖ < R := by
    intro c
    simpa only [Metric.mem_ball, dist_zero_right] using (τ.symm c.val).property
  have hOrders := sum_indexed_orders_le_openRootCount
    (movingDiscriminantPolynomial p q) (moving_discriminant_ne_zero p q hp hq hdeg hcop)
    (fun c : C => (τ.symm c.val).val) hInjective R hNorm
  have hFinal := hBound.2
  simp only [hDegree] at hFinal
  rw [hCharges] at hFinal
  exact hFinal.trans (Nat.mul_le_mul_left 2 hOrders)

theorem exists_disk_cut_coordinates (p q : Polynomial ℂ) (R : ℝ) (hR : 0 < R)
    (hZero : (0 : ℂ) ∈ regularValues p q) :
    ∃ (τ : Metric.ball (0 : ℂ) R ≃ₜ ℂ) (ε : ℝ) (hε : 0 < ε),
      heightsSeparated (transportedCriticalValues p q R τ) ε ∧
      ∃ b : Punctured (transportedCriticalValues p q R τ),
        b.val ∈ slitPlane (transportedCriticalValues p q R τ) := by
  let τ₀ := (planeBallHomeomorph R hR).symm
  let C₀ := transportedCriticalValues p q R τ₀
  have hC₀ := transportedCriticalValues_finite p q R τ₀
  let y : diskRegularValues p q R := ⟨0, by simpa using hR, hZero⟩
  let b₀ := regularBaseHomeomorph p q R τ₀ y
  let a := derivedCutAtlas C₀ hC₀ b₀.val b₀.property
  let σ := NLAGenericPlaneCoordinates.shearHomeomorph a.parameter
  let τ := τ₀.trans σ
  have hC : transportedCriticalValues p q R τ = σ '' C₀ := by
    exact (Set.image_image σ τ₀ (diskCriticalSet p q R)).symm
  have hSep : heightsSeparated (transportedCriticalValues p q R τ) a.width := by
    rw [hC]
    exact a.separated
  let b := regularBaseHomeomorph p q R τ y
  have hBase : b.val = σ b₀.val := rfl
  refine ⟨τ, a.width, a.width_pos, hSep, b, ?_⟩
  change σ b₀.val ∈ slitPlane (transportedCriticalValues p q R τ)
  rw [hC]
  exact a.baseInSlit

/-- No cut, chart, component-degree, local action or collision-count witness
is supplied. The radius may meet critical values on its boundary. -/
theorem higher_sum_le_twice_moving_count (p q : Polynomial ℂ) (hp : p.Monic)
    (hq : q ≠ 0) (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (R : ℝ) (hR : 0 < R) (hZero : (0 : ℂ) ∈ regularValues p q) :
    letI := component_index_finite p q hq hdeg hcop R hR hZero
    letI := Fintype.ofFinite (ConnectedComponents (diskPreimage p q R))
    (∑ c : ConnectedComponents (diskPreimage p q R),
      if 2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})
      then Nat.card (zeroComponent p q R hR ⁻¹' {c}) else 0) ≤
        2 * openRootCount (movingDiscriminantPolynomial p q) R := by
  letI := component_index_finite p q hq hdeg hcop R hR hZero
  letI := Fintype.ofFinite (ConnectedComponents (diskPreimage p q R))
  obtain ⟨τ, ε, hε, hSep, b, hb⟩ := exists_disk_cut_coordinates p q R hR hZero
  exact higher_sum_le_moving_count_of_coordinates p q hp hq hdeg hcop R hR hZero τ ε hε hSep b hb

/-- The same bound in the source's sum over the actual components of
degree at least two. Degrees are actual zero-fiber cardinalities. -/
theorem large_component_degree_sum_le_twice_moving_count
    (p q : Polynomial ℂ) (hp : p.Monic) (hq : q ≠ 0)
    (hdeg : q.degree < p.degree) (hcop : IsCoprime p q)
    (R : ℝ) (hR : 0 < R) (hZero : (0 : ℂ) ∈ regularValues p q) :
    letI := component_index_finite p q hq hdeg hcop R hR hZero
    letI := Fintype.ofFinite {c : ConnectedComponents (diskPreimage p q R) |
      2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})}
    (∑ c : {c : ConnectedComponents (diskPreimage p q R) |
      2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})},
      Nat.card (zeroComponent p q R hR ⁻¹' {c.val})) ≤
        2 * openRootCount (movingDiscriminantPolynomial p q) R := by
  letI := component_index_finite p q hq hdeg hcop R hR hZero
  letI := Fintype.ofFinite (ConnectedComponents (diskPreimage p q R))
  letI := Fintype.ofFinite {c : ConnectedComponents (diskPreimage p q R) |
    2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})}
  have hSum : (∑ c : {c : ConnectedComponents (diskPreimage p q R) |
      2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})},
      Nat.card (zeroComponent p q R hR ⁻¹' {c.val})) =
      ∑ c : ConnectedComponents (diskPreimage p q R),
        if 2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c})
        then Nat.card (zeroComponent p q R hR ⁻¹' {c}) else 0 := by
    rw [← Finset.sum_filter (fun c : ConnectedComponents (diskPreimage p q R) =>
      2 ≤ Nat.card (zeroComponent p q R hR ⁻¹' {c}))]
    apply Finset.sum_bij (fun c _ => c.val)
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩
    · intro c _ d _ h
      exact Subtype.ext h
    · intro c hc
      exact ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩
    · intro c _
      rfl
  rw [hSum]
  exact higher_sum_le_twice_moving_count p q hp hq hdeg hcop R hR hZero

end NLARationalHigherDegree

end

/-! Source rank-one matrix collision count and both Jensen ascent inequalities with all component/counting premises discharged. -/

noncomputable section

namespace NLASourceCollision

open Polynomial Set Metric Real
open DeterministicSpectralRegularisation NLADegreeOneStationaryCount NLAMarkedIndexPartition
open NLAActualDegreeOneBranch NLAGcdPencilReduction NLAPencilCollisionMultiplicity
open NLARationalCover NLAPolynomialDiskCount NLAJensenLayerCake NLAJensenMaximum
open NLAMatrixCollisionAssembly NLARationalHigherDegree
open scoped BigOperators Classical Interval Matrix.Norms.L2Operator

/-- The higher-degree bound for the actual reduced matrix pencil is
constructed from its polynomial data alone. -/
theorem actual_matrix_higher_component_bound {n : ℕ} (hn : 2 ≤ n)
    (D : SimpleMatrixPencil n) (R : ℝ) (hR : 0 < R)
    (hQ : rankOnePencilCoefficient D.B D.u D.v ≠ 0) :
    largeComponentDegreeSum hn D R hR hQ ≤
      2 * openRootCount (reducedMovingDiscriminant D.B.charpoly
        (rankOnePencilCoefficient D.B D.u D.v)) R := by
  have hZero := zero_regular_of_separable (movingP D) (movingQ D)
    (movingNumerator_separable _ _ D.B.charpoly_monic.ne_zero
      ((charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple))
  have hBound := large_component_degree_sum_le_twice_moving_count
    (movingP D) (movingQ D) (movingNumerator_monic _ _ D.B.charpoly_monic)
    (movingDenominator_ne_zero _ _ hQ)
    (matrix_reduced_degree_lt D.B D.u D.v (show 1 ≤ n by omega) hQ)
    (reduced_pair_coprime _ _ hQ) R hR hZero
  simpa only [largeComponentDegreeSum, movingP, movingQ, reducedMovingDiscriminant] using hBound

/-- Source Lemma 2.1 zero count for the actual matrix pencil. All component
and ramification arguments are discharged, including the zero-coefficient
case; no collision-count or topology witness remains a hypothesis. -/
theorem rank_one_collision_count {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (r : ℝ) (hr : 0 < r) :
    Nat.card (markedIndices D r) ≤
      2 * closedRootCount (pencilDiscriminantPolynomial D.B D.u D.v) (2 * r) :=
  all_radius_collision_counts_of_actual_higher_bounds hn D
    (actual_matrix_higher_component_bound hn D) r hr

/-- Source Lemma 2.1 ascent, with actual angular mean and attained circle
maximum. The strict marks, closed 2r disk, factor one half and factor eight
in the logarithm are retained. -/
theorem rank_one_discriminant_ascent {n : ℕ} (hn : 2 ≤ n) (D : SimpleMatrixPencil n)
    (h : ℝ) (hh : 0 < h) :
    (1 / 2 : ℝ) * (∑ i, logTwoPlus (h * ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ /
      (8 * NLASpectralBounds.nearestGap D.eigenvals i))) ≤
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial D.B D.u D.v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2) ∧
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.log (‖(pencilDiscriminantPolynomial D.B D.u D.v).eval (circleMap 0 h θ)‖ /
          ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2) ≤
      Real.log (circleMaximumNorm (fun z => (pencilDiscriminantPolynomial D.B D.u D.v).eval z) 0 h /
        ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval 0‖) / Real.log 2 :=
  source_ascent_of_actual_higher_component_bounds hn D
    (actual_matrix_higher_component_bound hn D) h hh

end NLASourceCollision

end

/-! Exact actual finite trial-node avoidance with source constants and derived failure counting. -/

noncomputable section

namespace NLAScalarNodeAvoidance

open Set Polynomial
open scoped Classical

def trialScale (D : ℝ) (j : ℕ) : ℝ := 1 + (j : ℝ) / D

def trialValue (D : ℝ) (j : ℕ) (a b : ℂ) : ℂ := a - b * (trialScale D j : ℂ)

def trialThreshold (D : ℝ) (a : ℂ) : ℝ := ‖a‖ / (10 * D)

def denominator (n : ℕ) : ℝ := 1000 * (n : ℝ) ^ 4

def trialParameter (n : ℕ) (t₀ : ℂ) (j : ℕ) : ℂ := t₀ * (trialScale (denominator n) j : ℂ)

theorem trialScale_bounds (D : ℝ) (M j : ℕ) (hD : 0 < D)
    (hM : 2 * (M : ℝ) ≤ D) (hj : j ≤ M) :
    1 ≤ trialScale D j ∧ trialScale D j ≤ 3 / 2 := by
  have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
  have hNonneg : 0 ≤ (j : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hD.le
  have hUpper : (j : ℝ) / D ≤ 1 / 2 := (div_le_iff₀ hD).mpr (by nlinarith)
  constructor <;> dsimp only [trialScale] <;> linarith

theorem trialThreshold_mul (D : ℝ) (hD : 0 < D) (a : ℂ) :
    trialThreshold D a * (10 * D) = ‖a‖ := by
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hD.ne')

/-- The small-b case excludes no trials. The coarse 3/2 scale bound is
enough to preserve the much smaller requested relative threshold. -/
theorem small_b_all_trials_pass (D : ℝ) (M j : ℕ) (hD : 1 ≤ D)
    (hM : 2 * (M : ℝ) ≤ D) (hj : j ≤ M) (a b : ℂ) (hb : ‖b‖ ≤ ‖a‖ / 2) :
    trialThreshold D a ≤ ‖trialValue D j a b‖ := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hs := trialScale_bounds D M j hDpos hM hj
  have hs0 : 0 ≤ trialScale D j := zero_le_one.trans hs.1
  have hT0 : 0 ≤ trialThreshold D a := div_nonneg (norm_nonneg _) (by linarith)
  have hTId := trialThreshold_mul D hDpos a
  have hTMono := mul_nonneg hT0 (sub_nonneg.mpr hD)
  have hTA : 10 * trialThreshold D a ≤ ‖a‖ := by nlinarith
  have hBS : ‖b‖ * trialScale D j ≤ 3 * ‖a‖ / 4 := by
    calc
      _ ≤ (‖a‖ / 2) * (3 / 2) := mul_le_mul hb hs.2 hs0 (by positivity)
      _ = _ := by ring
  have hAdd : trialValue D j a b + b * (trialScale D j : ℂ) = a := by
    dsimp only [trialValue]
    ring
  have hTri : ‖a‖ ≤ ‖trialValue D j a b‖ + ‖b‖ * trialScale D j := by
    calc
      ‖a‖ = ‖trialValue D j a b + b * (trialScale D j : ℂ)‖ := congrArg norm hAdd.symm
      _ ≤ ‖trialValue D j a b‖ + ‖b * (trialScale D j : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  nlinarith [norm_nonneg a]

theorem trial_values_separated (D : ℝ) (hD : 0 < D) (j k : ℕ) (hjk : j < k) (a b : ℂ) :
    ‖b‖ / D ≤ ‖trialValue D j a b - trialValue D k a b‖ := by
  have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
  have hDiffOne : 1 ≤ (k : ℝ) - (j : ℝ) := by linarith
  have hDiff0 : 0 ≤ (k : ℝ) - (j : ℝ) := by linarith
  have hDifference : trialValue D j a b - trialValue D k a b =
      b * (((k : ℝ) - (j : ℝ)) / D : ℝ) := by
    simp only [trialValue, trialScale, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_sub]
    ring
  have hNorm : ‖trialValue D j a b - trialValue D k a b‖ =
      ‖b‖ * (((k : ℝ) - (j : ℝ)) / D) := by
    rw [hDifference, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hDiff0 hD.le)]
  have hMul : ‖trialValue D j a b - trialValue D k a b‖ * D =
      ‖b‖ * ((k : ℝ) - (j : ℝ)) := by
    rw [hNorm, mul_assoc, div_mul_cancel₀ _ hD.ne']
  apply (div_le_iff₀ hD).mpr
  have hProduct := mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hDiffOne)
  nlinarith

theorem large_b_not_two_failures (D : ℝ) (hD : 0 < D) (j k : ℕ) (hjk : j < k)
    (a b : ℂ) (ha : a ≠ 0) (hb : ‖a‖ / 2 < ‖b‖)
    (hj : ‖trialValue D j a b‖ < trialThreshold D a)
    (hk : ‖trialValue D k a b‖ < trialThreshold D a) : False := by
  have hSep := (div_le_iff₀ hD).mp (trial_values_separated D hD j k hjk a b)
  have hSmall : ‖trialValue D j a b - trialValue D k a b‖ < 2 * trialThreshold D a :=
    lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
  have hSmallMul := mul_lt_mul_of_pos_right hSmall hD
  have hTId := trialThreshold_mul D hD a
  have hApos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  nlinarith

/-- Each nonzero node can exclude at most one actual candidate index. -/
theorem at_most_one_failure (D : ℝ) (M : ℕ) (hD : 1 ≤ D) (hM : 2 * (M : ℝ) ≤ D)
    (a b : ℂ) (ha : a ≠ 0) (j k : ℕ) (hjM : j ≤ M) (_hkM : k ≤ M)
    (hj : ‖trialValue D j a b‖ < trialThreshold D a)
    (hk : ‖trialValue D k a b‖ < trialThreshold D a) : j = k := by
  by_cases hb : ‖b‖ ≤ ‖a‖ / 2
  · exact False.elim (not_lt_of_ge (small_b_all_trials_pass D M j hD hM hjM a b hb) hj)
  have hbLarge : ‖a‖ / 2 < ‖b‖ := lt_of_not_ge hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact large_b_not_two_failures D (lt_of_lt_of_le zero_lt_one hD) j k hjk a b ha hbLarge hj hk
  · exact large_b_not_two_failures D (lt_of_lt_of_le zero_lt_one hD) k j hkj a b ha hbLarge hk hj

theorem failing_trials_card_le_one (D : ℝ) (M : ℕ) (hD : 1 ≤ D)
    (hM : 2 * (M : ℝ) ≤ D) (a b : ℂ) (ha : a ≠ 0) :
    (Finset.univ.filter (fun j : Fin (M + 1) =>
      ‖trialValue D j.val a b‖ < trialThreshold D a)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj k hk
  apply Fin.ext
  exact at_most_one_failure D M hD hM a b ha j.val k.val
    (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2

/-- The excluded set is defined by the actual failing inequalities at the
supplied nodes; no exclusion-set or per-node oracle is assumed. -/
theorem failing_candidates_card_le_nodes {ι : Type*} [Fintype ι]
    (n : ℕ) (D : ℝ) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (a b : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    (Finset.univ.filter (fun j : Fin (2 * n + 1) =>
      ∃ i, ‖trialValue D j.val (a i) (b i)‖ < trialThreshold D (a i))).card ≤ Fintype.card ι := by
  classical
  let badSet : Finset (Fin (2 * n + 1)) := Finset.univ.filter
    (fun j => ∃ i, ‖trialValue D j.val (a i) (b i)‖ < trialThreshold D (a i))
  have hWitness : ∀ j : badSet, ∃ i,
      ‖trialValue D j.val.val (a i) (b i)‖ < trialThreshold D (a i) :=
    fun j => (Finset.mem_filter.mp j.property).2
  choose bad hBad using hWitness
  have hM : 2 * ((2 * n : ℕ) : ℝ) ≤ D := by
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hInjective : Function.Injective bad := by
    intro j k h
    apply Subtype.ext
    apply Fin.ext
    apply at_most_one_failure D (2 * n) hD hM (a (bad j)) (b (bad j)) (ha _)
      j.val.val k.val.val (Nat.le_of_lt_succ j.val.isLt)
      (Nat.le_of_lt_succ k.val.isLt) (hBad j)
    rw [h]
    exact hBad k
  have hCard := Fintype.card_le_of_injective bad hInjective
  simpa only [Fintype.card_coe, badSet] using hCard

theorem exists_trial_for_finite_nodes {ι : Type*} [Fintype ι]
    (n : ℕ) (D : ℝ) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (hCard : Fintype.card ι ≤ n) (a b : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    ∃ j : Fin (2 * n + 1), ∀ i, trialThreshold D (a i) ≤ ‖trialValue D j.val (a i) (b i)‖ := by
  classical
  by_contra hGood
  push Not at hGood
  have hFull : (Finset.univ.filter (fun j : Fin (2 * n + 1) =>
      ∃ i, ‖trialValue D j.val (a i) (b i)‖ < trialThreshold D (a i))) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (hGood j)
  have hTooMany := failing_candidates_card_le_nodes n D hD hSpacing a b ha
  rw [hFull, Finset.card_univ, Fintype.card_fin] at hTooMany
  omega

theorem denominator_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ denominator n ∧ 4 * (n : ℝ) ≤ denominator n := by
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPower : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by decide)
  dsimp only [denominator]
  constructor <;> nlinarith

theorem source_trial_for_finite_nodes {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 2 ≤ n) (hCard : Fintype.card ι ≤ n)
    (a b : ι → ℂ) (ha : ∀ i, a i ≠ 0) :
    ∃ j : Fin (2 * n + 1), ∀ i,
      ‖a i‖ / (10000 * (n : ℝ) ^ 4) ≤ ‖trialValue (denominator n) j.val (a i) (b i)‖ := by
  obtain ⟨j, hj⟩ := exists_trial_for_finite_nodes n (denominator n)
    (denominator_bounds n hn).1 (denominator_bounds n hn).2 hCard a b ha
  have hTen : 10 * denominator n = 10000 * (n : ℝ) ^ 4 := by dsimp only [denominator]; ring
  exact ⟨j, fun i => by simpa only [trialThreshold, hTen] using hj i⟩

/-- The actual old-node guarantee of the paper, retaining its exact trial
parameters and constants. Polynomial construction and executed work are not
asserted by this scalar existence theorem. -/
theorem polynomial_node_avoidance (n : ℕ) (hn : 2 ≤ n) (p q : Polynomial ℂ)
    (nodes : Finset ℂ) (hCard : nodes.card ≤ n)
    (hNonzero : ∀ ξ ∈ nodes, p.eval ξ ≠ 0) (t₀ : ℂ) :
    ∃ j : ℕ, j ≤ 2 * n ∧ ∀ ξ ∈ nodes,
      ‖p.eval ξ‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (trialParameter n t₀ j) * q).eval ξ‖ := by
  classical
  have hCard' : Fintype.card nodes ≤ n := by simpa only [Fintype.card_coe] using hCard
  obtain ⟨j, hj⟩ := source_trial_for_finite_nodes n hn hCard'
    (fun ξ : nodes => p.eval ξ.val) (fun ξ : nodes => t₀ * q.eval ξ.val)
    (fun ξ => hNonzero ξ.val ξ.property)
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩
  intro ξ hξ
  have h := hj (⟨ξ, hξ⟩ : nodes)
  have hEq : (p - Polynomial.C (trialParameter n t₀ j.val) * q).eval ξ =
      trialValue (denominator n) j.val (p.eval ξ) (t₀ * q.eval ξ) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, trialParameter, trialValue]
    ring
  rw [hEq]
  exact h

end NLAScalarNodeAvoidance

end

/-! Actual fixed43-entry real-RAM node selector executes and halts within100n squared instructions with exact output and memory frame. -/

noncomputable section

namespace NLAScalarTrialSelector

open DeterministicSpectralRegularisation NLAScalarNodeAvoidance

def squareNorm (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

def testLeft (D σ : ℝ) (a b : ℂ) : ℝ :=
  (100 * D ^ 2) * ((a.re - b.re * σ) ^ 2 + (a.im - b.im * σ) ^ 2)

theorem squareNorm_eq_norm_sq (z : ℂ) : squareNorm z = ‖z‖ ^ 2 := by
  simpa only [squareNorm, Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm

theorem testLeft_eq (D σ : ℝ) (a b : ℂ) :
    testLeft D σ a b = (100 * D ^ 2) * ‖a - b * (σ : ℂ)‖ ^ 2 := by
  rw [← squareNorm_eq_norm_sq]
  simp only [testLeft, squareNorm, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im,
    Complex.mul_im, zero_add]

theorem test_fails_iff (D : ℝ) (hD : 0 < D) (j : ℕ) (a b : ℂ) :
    testLeft D (trialScale D j) a b < squareNorm a ↔
      ‖trialValue D j a b‖ < trialThreshold D a := by
  rw [testLeft_eq, squareNorm_eq_norm_sq]
  have hden : 0 < 10 * D := by positivity
  change 100 * D ^ 2 * ‖trialValue D j a b‖ ^ 2 < ‖a‖ ^ 2 ↔ _
  have hRewrite : 100 * D ^ 2 * ‖trialValue D j a b‖ ^ 2 =
      (‖trialValue D j a b‖ * (10 * D)) ^ 2 := by ring
  rw [hRewrite, sq_lt_sq₀ (mul_nonneg (norm_nonneg _) hden.le) (norm_nonneg _)]
  exact (lt_div_iff₀ hden).symm

/-- Fixed code, independent of n, m, coefficients and data. Indices 0=n,1=m;
input memory contains four real words per node. Index 3 is the returned trial,
real register 4 its scale. Every failed candidate restarts the finite row scan. -/
def selectorProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 0 2,
  .indexLiteral 4 0 3,
  .indexLiteral 5 0 4,
  .indexToReal 0 0 5,
  .mul 0 0 0 6,
  .mul 0 0 0 7,
  .literal 1 1000 8,
  .mul 0 0 1 9,
  .literal 1 1 10,
  .div 2 1 0 11,
  .mul 3 0 0 12,
  .literal 4 100 13,
  .mul 3 3 4 14,
  .indexToReal 4 3 15,
  .mul 4 4 2 16,
  .add 4 4 1 17,
  .indexLiteral 4 0 18,
  .indexLiteral 5 0 19,
  .indexBranchLT 4 1 20 40,
  .read 5 5 21,
  .indexAdd 5 5 2 22,
  .read 6 5 23,
  .indexAdd 5 5 2 24,
  .read 7 5 25,
  .indexAdd 5 5 2 26,
  .read 8 5 27,
  .indexAdd 5 5 2 28,
  .mul 9 7 4 29,
  .sub 9 5 9 30,
  .mul 10 8 4 31,
  .sub 10 6 10 32,
  .mul 11 9 9 33,
  .mul 12 10 10 34,
  .add 11 11 12 35,
  .mul 11 3 11 36,
  .mul 12 5 5 37,
  .mul 13 6 6 38,
  .add 12 12 13 39,
  .branchLT 11 12 42 41,
  .halt,
  .indexAdd 4 4 2 19,
  .indexAdd 3 3 2 14]

theorem selectorProgram_length : selectorProgram.length = 43 := by decide

def nodeWords (a b : ℂ) (k : ℕ) : ℝ :=
  if k = 0 then a.re else if k = 1 then a.im else if k = 2 then b.re else b.im

def rowLoadState (s : MachineState) (a b : ℂ) : MachineState :=
  {s with
    pc := 28
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 5 a.re) 6 a.im) 7 b.re) 8 b.im
    indices := Function.update s.indices 5 (s.indices 5 + 4)}

def rowVectorState (s : MachineState) : MachineState :=
  {s with
    pc := 32
    registers := Function.update
      (Function.update s.registers 9 (s.registers 5 - s.registers 7 * s.registers 4))
      10 (s.registers 6 - s.registers 8 * s.registers 4)}

def rowSquareState (s : MachineState) : MachineState :=
  {s with
    pc := 36
    registers := Function.update
      (Function.update
        (Function.update (Function.update s.registers 11 (s.registers 9 ^ 2))
          12 (s.registers 10 ^ 2)) 11 (s.registers 9 ^ 2 + s.registers 10 ^ 2))
      11 (s.registers 3 * (s.registers 9 ^ 2 + s.registers 10 ^ 2))}

def rowNormState (s : MachineState) : MachineState :=
  {s with
    pc := 39
    registers := Function.update
      (Function.update (Function.update s.registers 12 (s.registers 5 ^ 2))
        13 (s.registers 6 ^ 2))
      12 (s.registers 5 ^ 2 + s.registers 6 ^ 2)}

def rowCompareState (s : MachineState) : MachineState :=
  {s with pc := if s.registers 11 < s.registers 12 then 42 else 41}

def rowResult (s : MachineState) (a b : ℂ) : MachineState :=
  rowCompareState (rowNormState (rowSquareState (rowVectorState (rowLoadState s a b))))

theorem rowResult_pc (s : MachineState) (a b : ℂ) :
    (rowResult s a b).pc = if s.registers 3 *
      ((a.re - b.re * s.registers 4) ^ 2 + (a.im - b.im * s.registers 4) ^ 2)
      < squareNorm a then 42 else 41 := by
  simp [rowResult, rowCompareState, rowNormState, rowSquareState, rowVectorState,
    rowLoadState, squareNorm]
  rfl

theorem rowResult_frame (s : MachineState) (a b : ℂ) :
    (∀ k < 5, (rowResult s a b).registers k = s.registers k) ∧
    (∀ k, k ≠ 5 → (rowResult s a b).indices k = s.indices k) ∧
    (rowResult s a b).indices 5 = s.indices 5 + 4 ∧
    (rowResult s a b).memory = s.memory := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro k hk
    simp only [rowResult, rowCompareState, rowNormState, rowSquareState, rowVectorState,
      rowLoadState]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    simp only [rowResult, rowCompareState, rowNormState, rowSquareState, rowVectorState,
      rowLoadState, Function.update_of_ne hk]
  · simp only [rowResult, rowCompareState, rowNormState, rowSquareState, rowVectorState,
      rowLoadState, Function.update_self]

theorem execute_trans (p : Program) (t u : ℕ) (s a b : MachineState)
    (h : execute p t s = some a) (h' : execute p u a = some b) :
    execute p (t + u) s = some b := by
  rw [execute_add, h]
  exact h'

theorem selector_vector_execute (s : MachineState) (hpc : s.pc = 28) :
    execute selectorProgram 4 s = some (rowVectorState s) := by
  simp [execute, step, selectorProgram, hpc, rowVectorState, Function.update_idem]

theorem selector_square_execute (s : MachineState) (hpc : s.pc = 32) :
    execute selectorProgram 4 s = some (rowSquareState s) := by
  simp [execute, step, selectorProgram, hpc, rowSquareState, pow_two, Function.update_idem]

theorem selector_norm_execute (s : MachineState) (hpc : s.pc = 36) :
    execute selectorProgram 3 s = some (rowNormState s) := by
  simp [execute, step, selectorProgram, hpc, rowNormState, pow_two]

theorem selector_compare_execute (s : MachineState) (hpc : s.pc = 39) :
    execute selectorProgram 1 s = some (rowCompareState s) := by
  simp [execute, step, selectorProgram, hpc, rowCompareState]

theorem selector_row_execute (s : MachineState) (a b : ℂ)
    (hpc : s.pc = 20) (h1 : s.indices 2 = 1)
    (hmem : ∀ k < 4, s.memory (s.indices 5 + k) = nodeWords a b k) :
    execute selectorProgram 20 s = some (rowResult s a b) := by
  have h0 := hmem 0 (by omega)
  have h2 := hmem 1 (by omega)
  have h3 := hmem 2 (by omega)
  have h4 := hmem 3 (by omega)
  norm_num only [nodeWords, Nat.add_zero, ↓reduceIte] at h0 h2 h3 h4
  have hLoad : execute selectorProgram 8 s = some (rowLoadState s a b) := by
    simp [execute, step, selectorProgram, hpc, h1, h0, h2, h3, h4,
      rowLoadState, Nat.add_assoc, Function.update_idem]
  have hVec := selector_vector_execute (rowLoadState s a b) rfl
  have hSquare := selector_square_execute (rowVectorState (rowLoadState s a b)) rfl
  have hNorm := selector_norm_execute (rowSquareState (rowVectorState (rowLoadState s a b))) rfl
  have hCompare := selector_compare_execute
    (rowNormState (rowSquareState (rowVectorState (rowLoadState s a b)))) rfl
  exact execute_trans _ 19 1 s _ _
    (execute_trans _ 16 3 s _ _
      (execute_trans _ 12 4 s _ _ (execute_trans _ 8 4 s _ _ hLoad hVec) hSquare) hNorm) hCompare

structure Frame (D : ℝ) (m j : ℕ) (s : MachineState) : Prop where
  limit : s.indices 1 = m
  one : s.indices 2 = 1
  trial : s.indices 3 = j
  oneReal : s.registers 1 = 1
  inverse : s.registers 2 = 1 / D
  factor : s.registers 3 = 100 * D ^ 2
  scale : s.registers 4 = trialScale D j

structure Ready (D : ℝ) (m j i : ℕ) (s : MachineState) : Prop extends Frame D m j s where
  pc : s.pc = 19
  row : s.indices 4 = i
  pointer : s.indices 5 = 4 * i

theorem rowResult_frame_data (D : ℝ) (m j : ℕ) (s : MachineState) (a b : ℂ)
    (h : Frame D m j s) : Frame D m j (rowResult s a b) := by
  have hf := rowResult_frame s a b
  exact ⟨(hf.2.1 1 (by omega)).trans h.limit,
    (hf.2.1 2 (by omega)).trans h.one, (hf.2.1 3 (by omega)).trans h.trial,
    (hf.1 1 (by omega)).trans h.oneReal, (hf.1 2 (by omega)).trans h.inverse,
    (hf.1 3 (by omega)).trans h.factor, (hf.1 4 (by omega)).trans h.scale⟩

theorem frame_pc (D : ℝ) (m j : ℕ) (s : MachineState) (pc : ℕ)
    (h : Frame D m j s) : Frame D m j {s with pc := pc} :=
  ⟨h.limit, h.one, h.trial, h.oneReal, h.inverse, h.factor, h.scale⟩

def passedState (s : MachineState) (a b : ℂ) : MachineState :=
  let u := rowResult {s with pc := 20} a b
  {u with pc := 19, indices := Function.update u.indices 4 (s.indices 4 + 1)}

theorem passedState_ready (D : ℝ) (m j i : ℕ) (s : MachineState) (a b : ℂ)
    (h : Ready D m j i s) : Ready D m j (i + 1) (passedState s a b) := by
  have hf := rowResult_frame_data D m j {s with pc := 20} a b
    (frame_pc D m j s 20 h.toFrame)
  refine ⟨?_, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hf.oneReal, hf.inverse, hf.factor, hf.scale⟩
    · simpa [passedState] using hf.limit
    · simpa [passedState] using hf.one
    · simpa [passedState] using hf.trial
  · simp [passedState, h.row]
  · have hp := (rowResult_frame {s with pc := 20} a b).2.2.1
    simp only [passedState, Function.update_of_ne (by omega : (5 : ℕ) ≠ 4), hp, h.pointer]
    omega

theorem passedState_memory (s : MachineState) (a b : ℂ) :
    (passedState s a b).memory = s.memory := rfl

theorem selector_guard_execute (D : ℝ) (m j i : ℕ) (s : MachineState)
    (h : Ready D m j i s) :
    execute selectorProgram 1 s = some {s with pc := if i < m then 20 else 40} := by
  simp [execute, step, selectorProgram, h.pc, h.row, h.limit]

theorem selector_pass_row (D : ℝ) (m j i : ℕ) (s : MachineState)
    (h : Ready D m j i s) (hi : i < m) (a b : ℂ)
    (hmem : ∀ k < 4, s.memory (4 * i + k) = nodeWords a b k)
    (hgood : ¬testLeft D (trialScale D j) a b < squareNorm a) :
    execute selectorProgram 22 s = some (passedState s a b) := by
  have hguard : execute selectorProgram 1 s = some {s with pc := 20} := by
    simpa only [ite_eq_left hi] using selector_guard_execute D m j i s h
  have hrow := selector_row_execute {s with pc := 20} a b rfl h.one
    (by simpa only [h.pointer] using hmem)
  have hpc : (rowResult {s with pc := 20} a b).pc = 41 := by
    rw [rowResult_pc]
    change ¬100 * D ^ 2 * ((a.re - b.re * trialScale D j) ^ 2 +
      (a.im - b.im * trialScale D j) ^ 2) < squareNorm a at hgood
    simp only [h.factor, h.scale, ite_eq_right hgood]
  have hincr : execute selectorProgram 1 (rowResult {s with pc := 20} a b) =
      some (passedState s a b) := by
    simp [execute, step, selectorProgram, hpc, passedState,
      (rowResult_frame {s with pc := 20} a b).2.1 2 (by omega), h.one,
      (rowResult_frame {s with pc := 20} a b).2.1 4 (by omega)]
  exact execute_trans _ 21 1 s _ _ (execute_trans _ 1 20 s _ _ hguard hrow) hincr

theorem selector_fail_row (D : ℝ) (m j i : ℕ) (s : MachineState)
    (h : Ready D m j i s) (hi : i < m) (a b : ℂ)
    (hmem : ∀ k < 4, s.memory (4 * i + k) = nodeWords a b k)
    (hbad : testLeft D (trialScale D j) a b < squareNorm a) :
    execute selectorProgram 21 s = some (rowResult {s with pc := 20} a b) ∧
      (rowResult {s with pc := 20} a b).pc = 42 := by
  constructor
  · have hguard : execute selectorProgram 1 s = some {s with pc := 20} := by
      simpa only [ite_eq_left hi] using selector_guard_execute D m j i s h
    exact execute_trans _ 1 20 s _ _ hguard
      (selector_row_execute _ a b rfl h.one (by simpa only [h.pointer] using hmem))
  · rw [rowResult_pc]
    change 100 * D ^ 2 * ((a.re - b.re * trialScale D j) ^ 2 +
      (a.im - b.im * trialScale D j) ^ 2) < squareNorm a at hbad
    simp only [h.factor, h.scale, ite_eq_left hbad]

def rowMemory (m : ℕ) (a b : ℕ → ℂ) (memory : ℕ → ℝ) : Prop :=
  ∀ i < m, ∀ k < 4, memory (4 * i + k) = nodeWords (a i) (b i) k

theorem scan_candidate (D : ℝ) (m j : ℕ) (a b : ℕ → ℂ)
    (remaining i : ℕ) (s : MachineState) (hcount : i + remaining = m)
    (h : Ready D m j i s) (hmem : rowMemory m a b s.memory)
    (hPrevious : ∀ k < i, ¬testLeft D (trialScale D j) (a k) (b k) < squareNorm (a k)) :
    ∃ (t : ℕ) (u : MachineState), execute selectorProgram t s = some u ∧
      t ≤ 22 * remaining + 1 ∧ Frame D m j u ∧ u.memory = s.memory ∧
      ((u.pc = 40 ∧ ∀ k < m, ¬testLeft D (trialScale D j) (a k) (b k) < squareNorm (a k)) ∨
        (u.pc = 42 ∧ ∃ k < m, testLeft D (trialScale D j) (a k) (b k) < squareNorm (a k))) := by
  induction remaining generalizing i s with
  | zero =>
    have him : i = m := by omega
    have hguard : execute selectorProgram 1 s = some {s with pc := 40} := by
      simpa only [him, lt_self_iff_false, ite_false] using selector_guard_execute D m j i s h
    refine ⟨1, {s with pc := 40}, hguard, by omega, frame_pc D m j s 40 h.toFrame, rfl, Or.inl ⟨rfl, ?_⟩⟩
    simpa only [him] using hPrevious
  | succ remaining ih =>
    have hi : i < m := by omega
    by_cases hbad : testLeft D (trialScale D j) (a i) (b i) < squareNorm (a i)
    · have hfail := selector_fail_row D m j i s h hi (a i) (b i) (hmem i hi) hbad
      refine ⟨21, rowResult {s with pc := 20} (a i) (b i), hfail.1, by omega,
        rowResult_frame_data D m j _ _ _ (frame_pc D m j s 20 h.toFrame), rfl,
        Or.inr ⟨hfail.2, i, hi, hbad⟩⟩
    · let v := passedState s (a i) (b i)
      have hv : Ready D m j (i + 1) v := passedState_ready D m j i s (a i) (b i) h
      have hvMem : rowMemory m a b v.memory := hmem
      have hvPrevious : ∀ k < i + 1,
          ¬testLeft D (trialScale D j) (a k) (b k) < squareNorm (a k) := by
        intro k hk
        by_cases hki : k < i
        · exact hPrevious k hki
        · have hEq : k = i := by omega
          simpa only [hEq] using hbad
      obtain ⟨t, u, hrun, ht, hu, hum, hresult⟩ := ih (i + 1) v (by omega) hv hvMem hvPrevious
      refine ⟨22 + t, u, execute_trans _ 22 t s v u
        (selector_pass_row D m j i s h hi (a i) (b i) (hmem i hi) hbad) hrun,
        by omega, hu, ?_, hresult⟩
      exact hum

def nextCandidateState (D : ℝ) (j : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 19
    registers := Function.update s.registers 4 (trialScale D (j + 1))
    indices := Function.update
      (Function.update (Function.update s.indices 3 (j + 1)) 4 0) 5 0}

theorem nextCandidate_ready (D : ℝ) (m j : ℕ) (s : MachineState) (h : Frame D m j s) :
    Ready D m (j + 1) 0 (nextCandidateState D j s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩ <;>
    simp [nextCandidateState, h.limit, h.one, h.oneReal, h.inverse, h.factor]

theorem selector_next_candidate (D : ℝ) (m j : ℕ) (s : MachineState)
    (hpc : s.pc = 42) (h : Frame D m j s) :
    execute selectorProgram 6 s = some (nextCandidateState D j s) := by
  simp [execute, step, selectorProgram, hpc, h.one, h.trial, h.inverse, h.oneReal,
    nextCandidateState, trialScale, div_eq_mul_inv, add_comm, Function.update_idem]

theorem seek_passing_candidate (D : ℝ) (m : ℕ) (a b : ℕ → ℂ) (fuel j : ℕ)
    (hTarget : ∀ k < m,
      ¬testLeft D (trialScale D (j + fuel)) (a k) (b k) < squareNorm (a k))
    (s : MachineState) (h : Ready D m j 0 s) (hmem : rowMemory m a b s.memory) :
    ∃ (t : ℕ) (u : MachineState) (j' : ℕ), execute selectorProgram t s = some u ∧
      t ≤ (fuel + 1) * (22 * m + 7) ∧ j ≤ j' ∧ j' ≤ j + fuel ∧
      u.pc = 40 ∧ Frame D m j' u ∧ u.memory = s.memory ∧
      (∀ k < m, ¬testLeft D (trialScale D j') (a k) (b k) < squareNorm (a k)) := by
  induction fuel generalizing j s with
  | zero =>
    obtain ⟨t, u, hrun, ht, hu, hum, hresult⟩ :=
      scan_candidate D m j a b m 0 s (by omega) h hmem (by omega)
    rcases hresult with hgood | hbad
    · exact ⟨t, u, j, hrun, by omega, le_refl _, by omega, hgood.1, hu, hum, hgood.2⟩
    · obtain ⟨k, hk, hfail⟩ := hbad.2
      have hPass : ¬testLeft D (trialScale D j) (a k) (b k) < squareNorm (a k) := by
        simpa only [Nat.add_zero] using hTarget k hk
      exact False.elim (hPass hfail)
  | succ fuel ih =>
    obtain ⟨t, u, hrun, ht, hu, hum, hresult⟩ :=
      scan_candidate D m j a b m 0 s (by omega) h hmem (by omega)
    rcases hresult with hgood | hbad
    · exact ⟨t, u, j, hrun, by nlinarith, le_refl _, by omega, hgood.1, hu, hum, hgood.2⟩
    · let v := nextCandidateState D j u
      have hv := nextCandidate_ready D m j u hu
      have hvMem : rowMemory m a b v.memory := by simpa only [v, nextCandidateState, hum] using hmem
      have hTarget' : ∀ k < m,
          ¬testLeft D (trialScale D (j + 1 + fuel)) (a k) (b k) < squareNorm (a k) := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using hTarget
      obtain ⟨t', u', j', hrun', ht', hj', hJ', hpc', hf', hm', hg'⟩ := ih (j + 1) hTarget' v hv hvMem
      refine ⟨t + 6 + t', u', j', execute_trans _ (t + 6) t' s v u'
        (execute_trans _ t 6 s u v hrun (selector_next_candidate D m j u hbad.1 hu)) hrun',
        by nlinarith, by omega, by omega, hpc', hf', ?_, hg'⟩
      exact hm'.trans hum

def setupIndexState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update
      (Function.update (Function.update s.indices 2 1) 3 0) 4 0) 5 0}

def setupPowerState (s : MachineState) (n : ℕ) : MachineState :=
  let x : ℝ := n
  let r := Function.update s.registers 0 x
  let r := Function.update r 0 (x * x)
  let r := Function.update r 0 ((x * x) * (x * x))
  let r := Function.update r 1 1000
  {s with pc := 9, registers := Function.update r 0 (((x * x) * (x * x)) * 1000)}

def setupConstantState (s : MachineState) : MachineState :=
  let D := s.registers 0
  let r := Function.update s.registers 1 1
  let r := Function.update r 2 (1 / D)
  let r := Function.update r 3 (D * D)
  let r := Function.update r 4 100
  {s with pc := 14, registers := Function.update r 3 ((D * D) * 100)}

def trialStartState (D : ℝ) (j : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 19
    registers := Function.update s.registers 4 (trialScale D j)
    indices := Function.update (Function.update s.indices 4 0) 5 0}

theorem selector_setup_indices (s : MachineState) (hpc : s.pc = 0) :
    execute selectorProgram 4 s = some (setupIndexState s) := by
  simp [execute, step, selectorProgram, hpc, setupIndexState]

theorem selector_setup_power (s : MachineState) (n : ℕ)
    (hpc : s.pc = 4) (hn : s.indices 0 = n) :
    execute selectorProgram 5 s = some (setupPowerState s n) := by
  simp [execute, step, selectorProgram, hpc, hn, setupPowerState, Function.update_idem]

theorem selector_setup_constants (s : MachineState) (hpc : s.pc = 9)
    (hD : s.registers 0 ≠ 0) :
    execute selectorProgram 5 s = some (setupConstantState s) := by
  simp [execute, step, selectorProgram, hpc, hD, setupConstantState]

theorem selector_start_trial (D : ℝ) (j : ℕ) (s : MachineState)
    (hpc : s.pc = 14) (hj : s.indices 3 = j)
    (h1 : s.registers 1 = 1) (hInv : s.registers 2 = 1 / D) :
    execute selectorProgram 5 s = some (trialStartState D j s) := by
  simp [execute, step, selectorProgram, hpc, hj, h1, hInv, trialStartState,
    trialScale, div_eq_mul_inv, add_comm, Function.update_idem]

theorem trialStart_ready (D : ℝ) (m j : ℕ) (s : MachineState)
    (hM : s.indices 1 = m) (hOne : s.indices 2 = 1) (hJ : s.indices 3 = j)
    (h1 : s.registers 1 = 1) (hInv : s.registers 2 = 1 / D)
    (hFactor : s.registers 3 = 100 * D ^ 2) : Ready D m j 0 (trialStartState D j s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩ <;>
    simp [trialStartState, hM, hOne, hJ, h1, hInv, hFactor]

theorem selector_initialise (n m : ℕ) (hn : 2 ≤ n) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = n) (hM : s.indices 1 = m) :
    ∃ u : MachineState, execute selectorProgram 19 s = some u ∧
      Ready (denominator n) m 0 0 u ∧ u.memory = s.memory := by
  let v := setupIndexState s
  let w := setupPowerState v n
  let x := setupConstantState w
  let u := trialStartState (denominator n) 0 x
  have hDen : ((n : ℝ) * n) * ((n : ℝ) * n) * 1000 = denominator n := by
    dsimp only [denominator]
    ring
  have hw0 : w.registers 0 = denominator n := by
    simp only [w, setupPowerState, Function.update_self]
    exact hDen
  have hDenPos : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  have hx1 : x.registers 1 = 1 := by simp [x, setupConstantState]
  have hxInv : x.registers 2 = 1 / denominator n := by simp [x, setupConstantState, hw0]
  have hxFactor : x.registers 3 = 100 * denominator n ^ 2 := by
    simp only [x, setupConstantState, Function.update_self, hw0]
    ring
  have hxM : x.indices 1 = m := by simp [x, w, v, setupConstantState, setupPowerState, setupIndexState, hM]
  have hxOne : x.indices 2 = 1 := by simp [x, w, v, setupConstantState, setupPowerState, setupIndexState]
  have hxJ : x.indices 3 = 0 := by simp [x, w, v, setupConstantState, setupPowerState, setupIndexState]
  refine ⟨u, ?_, trialStart_ready _ _ _ x hxM hxOne hxJ hx1 hxInv hxFactor, rfl⟩
  exact execute_trans _ 14 5 s x u
    (execute_trans _ 9 5 s w x
      (execute_trans _ 4 5 s v w (selector_setup_indices s hpc)
        (selector_setup_power v n rfl (by simpa [v, setupIndexState] using hN)))
      (selector_setup_constants w rfl (by rw [hw0]; exact hDenPos.ne')))
    (selector_start_trial _ 0 x rfl hxJ hx1 hxInv)

/-- Actual execution of the one fixed 43-entry program. Data words are
evaluated a,b values, not polynomial or comparison oracles. Output is index 3
and real scale register 4. This quadratic scan does not assert the paper's
faster closest-integer exclusion cost. All memory is preserved. -/
theorem selector_correct (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = n) (hM : s.indices 1 = m)
    (hmem : rowMemory m a b s.memory) :
    ∃ (t : ℕ) (u : MachineState) (j : ℕ),
      execute selectorProgram t s = some u ∧ Halted selectorProgram u ∧
      t ≤ 100 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = trialScale (denominator n) j ∧ u.memory = s.memory ∧
      ∀ k < m, ‖a k‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖trialValue (denominator n) j (a k) (b k)‖ := by
  obtain ⟨J, hJ⟩ := source_trial_for_finite_nodes n hn
    (by simpa only [Fintype.card_fin] using hm)
    (fun k : Fin m => a k.val) (fun k : Fin m => b k.val)
    (fun k => ha k.val k.isLt)
  have hD : 0 < denominator n := lt_of_lt_of_le zero_lt_one (denominator_bounds n hn).1
  have hTen : 10 * denominator n = 10000 * (n : ℝ) ^ 4 := by dsimp only [denominator]; ring
  have hTarget : ∀ k < m,
      ¬testLeft (denominator n) (trialScale (denominator n) (0 + J.val)) (a k) (b k) < squareNorm (a k) := by
    intro k hk hbad
    simp only [Nat.zero_add] at hbad
    have hFail := (test_fails_iff (denominator n) hD J.val (a k) (b k)).mp hbad
    have hPass : trialThreshold (denominator n) (a k) ≤
        ‖trialValue (denominator n) J.val (a k) (b k)‖ := by
      simpa only [trialThreshold, hTen] using hJ (⟨k, hk⟩ : Fin m)
    exact not_lt_of_ge hPass hFail
  obtain ⟨v, hInit, hv, hvMem⟩ := selector_initialise n m hn s hpc hN hM
  have hVMem : rowMemory m a b v.memory := by simpa only [hvMem] using hmem
  obtain ⟨t, u, j, hRun, ht, _, hj, hHalt, hu, huMem, hPass⟩ :=
    seek_passing_candidate (denominator n) m a b J.val 0 hTarget v hv hVMem
  have hJBound : J.val ≤ 2 * n := Nat.le_of_lt_succ J.isLt
  have hCost : t ≤ (2 * n + 1) * (22 * n + 7) :=
    ht.trans (Nat.mul_le_mul (by omega) (by omega))
  have hFinalCost : 19 + t ≤ 100 * n ^ 2 := by
    have hSq : 2 * n ≤ n ^ 2 := by nlinarith
    nlinarith
  refine ⟨19 + t, u, j, execute_trans _ 19 t s v u hInit hRun,
    ?_, hFinalCost, by omega, hu.trial, hu.scale, huMem.trans hvMem, ?_⟩
  · simp [Halted, selectorProgram, hHalt]
  · intro k hk
    have hGood : trialThreshold (denominator n) (a k) ≤
        ‖trialValue (denominator n) j (a k) (b k)‖ :=
      le_of_not_gt (fun hFail => hPass k hk ((test_fails_iff _ hD _ _ _).mpr hFail))
    simpa only [trialThreshold, hTen] using hGood

/-- Polynomial-facing input contract. The memory values are exactly p(ξ),
t₀q(ξ), prepared before this scan; the scan makes no evaluation-cost claim. -/
theorem polynomial_selector_correct (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n)
    (p q : Polynomial ℂ) (ξ : ℕ → ℂ) (t₀ : ℂ)
    (hNonzero : ∀ k < m, p.eval (ξ k) ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = n) (hM : s.indices 1 = m)
    (hmem : rowMemory m (fun k => p.eval (ξ k)) (fun k => t₀ * q.eval (ξ k)) s.memory) :
    ∃ (t : ℕ) (u : MachineState) (j : ℕ),
      execute selectorProgram t s = some u ∧ Halted selectorProgram u ∧
      t ≤ 100 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = trialScale (denominator n) j ∧ u.memory = s.memory ∧
      ∀ k < m, ‖p.eval (ξ k)‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (t₀ * (u.registers 4 : ℂ)) * q).eval (ξ k)‖ := by
  obtain ⟨t, u, j, hRun, hHalt, hCost, hj, hIndex, hScale, hMemory, hGood⟩ :=
    selector_correct n m hn hm (fun k => p.eval (ξ k)) (fun k => t₀ * q.eval (ξ k))
      hNonzero s hpc hN hM hmem
  refine ⟨t, u, j, hRun, hHalt, hCost, hj, hIndex, hScale, hMemory, ?_⟩
  intro k hk
  have hEq : (p - Polynomial.C (t₀ * (u.registers 4 : ℂ)) * q).eval (ξ k) =
      trialValue (denominator n) j (p.eval (ξ k)) (t₀ * q.eval (ξ k)) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hScale, trialValue]
    ring
  rw [hEq]
  exact hGood k hk

end NLAScalarTrialSelector

end

