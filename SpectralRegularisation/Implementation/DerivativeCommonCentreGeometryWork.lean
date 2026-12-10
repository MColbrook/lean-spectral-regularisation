module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! AI development: finite-occurrence minimum disks for manuscript Lemma paper-derivative.
This module constructs the minimizing disk. It does not assume distinct roots or
positive minimum radius. The polynomial derivative local-capture assertion is separate.
Pinned Mathlib compact extreme-value, finite sup and finite-cardinality APIs are reused. -/
noncomputable section
namespace NLADerivativeCommonCentreGeometry
open scoped BigOperators

noncomputable def coverRadius {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) (c : ℂ) : ℝ := S.sup' hS (fun i => dist (a i) c)

theorem dist_le_coverRadius {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) {i : ι} (hi : i ∈ S) (c : ℂ) :
    dist (a i) c ≤ coverRadius a S hS c := by
  simpa only [coverRadius] using (Finset.le_sup' (fun j => dist (a j) c) hi)

theorem coverRadius_nonneg {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) (c : ℂ) : 0 ≤ coverRadius a S hS c := by
  let i := hS.choose
  have hi : i ∈ S := hS.choose_spec
  exact dist_nonneg.trans (dist_le_coverRadius a S hS hi c)

theorem coverRadius_le {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) (c : ℂ) (R : ℝ) (h : ∀ i ∈ S, dist (a i) c ≤ R) :
    coverRadius a S hS c ≤ R := Finset.sup'_le hS _ h

theorem continuous_coverRadius {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) : Continuous (coverRadius a S hS) := by
  exact Continuous.finset_sup'_apply hS (fun i hi => continuous_const.dist continuous_id)

theorem exists_minimizing_centre {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) : ∃ c : ℂ, ∀ z : ℂ, coverRadius a S hS c ≤ coverRadius a S hS z := by
  let j := hS.choose
  have hj : j ∈ S := hS.choose_spec
  let R := coverRadius a S hS 0 + dist (a j) 0
  have hR : 0 ≤ R := add_nonneg (coverRadius_nonneg a S hS 0) dist_nonneg
  have h0 : (0 : ℂ) ∈ Metric.closedBall 0 R := by simpa using hR
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0, h0⟩ (continuous_coverRadius a S hS).continuousOn
  refine ⟨c, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall 0 R
  · exact hmin hz
  · have hzR : R < dist z 0 := lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hz)
    have htri := dist_triangle z (a j) 0
    have hjrad := dist_le_coverRadius a S hS hj z
    rw [dist_comm (a j) z] at hjrad
    have hbound : coverRadius a S hS 0 ≤ coverRadius a S hS z := by dsimp [R] at hzR; linarith
    exact (hmin h0).trans hbound

theorem exists_least_disk_for_subset {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (hS : S.Nonempty) : ∃ c : ℂ, ∃ R : ℝ, 0 ≤ R ∧
      (∀ i ∈ S, dist (a i) c ≤ R) ∧
      ∀ z : ℂ, ∀ T : ℝ, (∀ i ∈ S, dist (a i) z ≤ T) → R ≤ T := by
  obtain ⟨c, hc⟩ := exists_minimizing_centre a S hS
  exact ⟨c, coverRadius a S hS c, coverRadius_nonneg a S hS c,
    fun i hi => dist_le_coverRadius a S hS hi c,
    fun z T hT => (hc z).trans (coverRadius_le a S hS z T hT)⟩


theorem exists_least_k_disk {m : ℕ} (a : Fin m → ℂ) (k : ℕ)
    (hk : 0 < k) (hkm : k ≤ m) :
    ∃ c : ℂ, ∃ R : ℝ, ∃ S : Finset (Fin m), 0 ≤ R ∧ S.card=k ∧
      (∀ i ∈ S, dist (a i) c ≤ R) ∧
      ∀ z : ℂ, ∀ T : ℝ, ∀ J : Finset (Fin m), J.card=k →
        (∀ i ∈ J, dist (a i) z ≤ T) → R ≤ T := by
  classical
  let family := (Finset.univ : Finset (Fin m)).powersetCard k
  have hfamily : family.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkm)
  have hEach : ∀ J : {S : Finset (Fin m) // S ∈ family},
      ∃ c : ℂ, ∃ R : ℝ, 0 ≤ R ∧ (∀ i ∈ J.val, dist (a i) c ≤ R) ∧
        ∀ z : ℂ, ∀ T : ℝ, (∀ i ∈ J.val, dist (a i) z ≤ T) → R ≤ T := by
    intro J
    have hcard : J.val.card=k := (Finset.mem_powersetCard.mp J.property).2
    exact exists_least_disk_for_subset a J.val (Finset.card_pos.mp (by omega))
  choose centres radii hnonneg hcover hleast using hEach
  have hatt : family.attach.Nonempty := by simpa using hfamily
  obtain ⟨J, hJ, hmin⟩ := family.attach.exists_min_image radii hatt
  refine ⟨centres J, radii J, J.val, hnonneg J,
    (Finset.mem_powersetCard.mp J.property).2, hcover J, ?_⟩
  intro z T K hK hCov
  have hKmem : K ∈ family := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩
  let K' : {S : Finset (Fin m) // S ∈ family} := ⟨K,hKmem⟩
  exact (hmin K' (Finset.mem_attach _ _)).trans (hleast K' z T hCov)

theorem common_occurrence {m k : ℕ} (S T : Finset (Fin m))
    (hS : S.card=k) (hT : T.card=k) (hMajority : m < 2*k) :
    ∃ i : Fin m, i ∈ S ∧ i ∈ T := by
  have hsum := Finset.card_union_add_card_inter S T
  have hunion := Finset.card_le_univ (S ∪ T)
  have hpos : 0 < (S ∩ T).card := by
    simp only [Fintype.card_fin] at hunion
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩

/-- A local capture theorem yields one common point after constructing the
least-radius occurrence disk. For the manuscript take k=l+1, L=2*(m-l)
and Z the actual roots of the l-th derivative. The local derivative capture
premise is explicit and remains to be proved by polynomial coefficient analysis. -/
theorem common_point_of_local_capture {m k : ℕ} (a : Fin m → ℂ)
    (hk : 0 < k) (hkm : k ≤ m) (hMajority : m < 2*k)
    (Z : Set ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hLocal : ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m),
      0 ≤ R → S.card=k → (∀ i ∈ S, dist (a i) c ≤ R) →
      ∃ z ∈ Z, dist z c ≤ L*R) :
    ∃ z ∈ Z, ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m),
      k ≤ S.card → (∀ i ∈ S, dist (a i) c ≤ R) → dist z c ≤ (L+2)*R := by
  classical
  obtain ⟨c0, R0, S0, hR0, hS0, hCov0, hmin⟩ := exists_least_k_disk a k hk hkm
  obtain ⟨z, hz, hzc⟩ := hLocal c0 R0 S0 hR0 hS0 hCov0
  refine ⟨z,hz,?_⟩
  intro c R S hS hCov
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hS
  have hCovT : ∀ i ∈ T, dist (a i) c ≤ R := fun i hi => hCov i (hTS hi)
  have hRmin := hmin c R T hT hCovT
  obtain ⟨i,hi0,hiT⟩ := common_occurrence S0 T hS0 hT hMajority
  have hcentres : dist c0 c ≤ R0+R := by
    have htri := dist_triangle c0 (a i) c
    rw [dist_comm c0 (a i)] at htri
    exact htri.trans (add_le_add (hCov0 i hi0) (hCovT i hiT))
  have htri := (dist_triangle z c0 c).trans (add_le_add hzc hcentres)
  have hscale := mul_le_mul_of_nonneg_left hRmin hL
  nlinarith


/-- Exact source constants after the geometric minimization. Local derivative
capture is the only remaining analytic premise; no minimizing disk is supplied. -/
theorem source_common_point_of_local_capture {m l : ℕ} (a : Fin m → ℂ)
    (hHalf : m ≤ 2*l) (hlt : l < m) (Z : Set ℂ)
    (hLocal : ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m),
      0 ≤ R → S.card=l+1 → (∀ i ∈ S, dist (a i) c ≤ R) →
      ∃ z ∈ Z, dist z c ≤ 2*((m-l : ℕ):ℝ)*R) :
    ∃ z ∈ Z, ∀ c : ℂ, ∀ R : ℝ, ∀ S : Finset (Fin m),
      l+1 ≤ S.card → (∀ i ∈ S, dist (a i) c ≤ R) →
      dist z c ≤ (2*((m-l : ℕ):ℝ)+2)*R := by
  exact common_point_of_local_capture (k:=l+1) a (by omega) (by omega)
    (by omega) Z (2*((m-l : ℕ):ℝ)) (by positivity) hLocal

end NLADerivativeCommonCentreGeometry
end
