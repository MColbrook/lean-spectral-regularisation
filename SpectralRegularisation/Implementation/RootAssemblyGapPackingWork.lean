module


public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic

@[expose] public section

namespace NLARootAssemblyGapPacking

open MeasureTheory Metric
open scoped BigOperators

/-- Source equation `assembly-gap-packing`. Radii may be measured in the
full old spectrum even when only a subset of the old eigenvalues is retained.
Only the resulting pairwise inequalities between retained centers are needed.
The area and Cauchy–Schwarz steps use the pinned mathlib. -/
theorem gap_packing {p n : ℕ} (hp : p ≤ n) (z : Fin p → ℂ) (σ : Fin p → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hσ4 : ∀ i, σ i ≤ 4)
    (hz : ∀ i, ‖z i‖ ≤ 2)
    (hpair : ∀ i j, i ≠ j → σ i ≤ dist (z i) (z j)) :
    (∑ i, σ i ^ 2) ≤ 64 ∧
    (∑ i, σ i) ≤ 8 * Real.sqrt p ∧ 8 * Real.sqrt p ≤ 8 * Real.sqrt n := by
  classical
  let D := fun i => Metric.ball (z i) (σ i / 2)
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change dist x (z i) < σ i / 2 at hxi
    change dist x (z j) < σ j / 2 at hxj
    have hi := hpair i j hij
    have hj := hpair j i hij.symm
    rw [dist_comm (z j) (z i)] at hj
    have ht := dist_triangle (z i) x (z j)
    rw [dist_comm (z i) x] at ht
    linarith
  have hu : (⋃ i, D i) ⊆ Metric.ball (0 : ℂ) 4 := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    change dist x (z i) < σ i / 2 at hxi
    change dist x 0 < 4
    have ht := dist_triangle x (z i) 0
    simp only [dist_zero_right] at ht
    rw [dist_zero_right]
    linarith [hz i, hσ4 i]
  have area (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
      volume.real (Metric.ball c r) = r ^ 2 * Real.pi := by
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr, NNReal.coe_real_pi]
  have hA := measureReal_mono (μ := volume) hu
  rw [measureReal_iUnion_fintype hd (fun i => Metric.isOpen_ball.measurableSet),
    area 0 4 (by norm_num)] at hA
  have hlocal (i : Fin p) : volume.real (D i) = σ i ^ 2 * (Real.pi / 4) := by
    rw [show D i = Metric.ball (z i) (σ i / 2) from rfl, area _ _ (by linarith [hσ i])]
    ring
  simp_rw [hlocal] at hA
  rw [← Finset.sum_mul] at hA
  have hs : (∑ i, σ i ^ 2) ≤ 64 := by
    by_contra! hbad
    have hb := mul_lt_mul_of_pos_right hbad (show 0 < Real.pi / 4 by positivity)
    linarith only [hb, hA]
  refine ⟨hs, ?_, ?_⟩
  · have hc : (∑ i, σ i) ^ 2 ≤ (p : ℝ) * ∑ i, σ i ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := σ))
    have h := hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p))
    have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => hσ i)) (by positivity)).mp
    nlinarith only [h, hsqrt]
  · gcongr

end NLARootAssemblyGapPacking
