module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.GCongr

@[expose] public section

noncomputable section

namespace NLATropicalRadiusComparison

open scoped BigOperators

/-- The upper-hull orientation test uses integer powers of positive field
    quantities. Logarithms appear only in this mathematical specification. -/
theorem orientation_power_iff (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * Real.log y ≤ (b : ℝ) * Real.log x + (a : ℝ) * Real.log z ↔
      y ^ (a + b) ≤ x ^ b * z ^ a := by
  have h := Real.log_le_log_iff (pow_pos hy (a+b)) (mul_pos (pow_pos hx b) (pow_pos hz a))
  simpa only [Real.log_mul (pow_ne_zero b hx.ne') (pow_ne_zero a hz.ne'), Real.log_pow] using h

theorem coefficient_orientation_power_iff (x y z : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * Real.log (Complex.normSq y) ≤
        (b : ℝ) * Real.log (Complex.normSq x) + (a : ℝ) * Real.log (Complex.normSq z) ↔
      Complex.normSq y ^ (a + b) ≤ Complex.normSq x ^ b * Complex.normSq z ^ a :=
  orientation_power_iff _ _ _ (Complex.normSq_pos.mpr hx)
    (Complex.normSq_pos.mpr hy) (Complex.normSq_pos.mpr hz) a b

def hingeValue {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ := ∑ j, max t (x j)

theorem max_increment_nonnegative (l u x : ℝ) (hlu : l ≤ u) :
    0 ≤ max u x - max l x :=
  sub_nonneg.mpr (max_le_max hlu le_rfl)

theorem max_increment_le (l u x : ℝ) (hlu : l ≤ u) :
    max u x - max l x ≤ u - l := by
  have h : max u x ≤ max l x + (u-l) := by
    apply max_le
    · linarith [le_max_left l x]
    · linarith [le_max_right l x]
  linarith

/-- After the i-th sorted break, at least i+1 hinge terms have unit slope. -/
theorem hinge_increment_lower {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (i : Fin n) (u : ℝ) (hu : x i ≤ u) :
    ((i.val : ℝ) + 1) * (u - x i) ≤ hingeValue x u - hingeValue x (x i) := by
  let f : Fin n → ℝ := fun j => max u (x j) - max (x i) (x j)
  have hSmall : ∑ j ∈ Finset.Iic i, f j = ((i.val : ℝ) + 1) * (u - x i) := by
    calc
      _ = ∑ _j ∈ Finset.Iic i, (u-x i) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≤ i := Finset.mem_Iic.mp hj
        simp [f, max_eq_left (hx hji), max_eq_left ((hx hji).trans hu)]
      _ = _ := by simp [Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring
  have hLe : ∑ j ∈ Finset.Iic i, f j ≤ ∑ j, f j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro j _ _
    exact max_increment_nonnegative _ _ _ hu
  rw [hSmall] at hLe
  simpa only [hingeValue, f, Finset.sum_sub_distrib] using hLe

/-- Before the i-th sorted break, at most i hinge terms can increase. -/
theorem hinge_increment_upper {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x)
    (i : Fin n) (l : ℝ) (hl : l ≤ x i) :
    hingeValue x (x i) - hingeValue x l ≤ (i.val : ℝ) * (x i-l) := by
  let f : Fin n → ℝ := fun j => max (x i) (x j) - max l (x j)
  have hRestrict : ∑ j ∈ Finset.Iio i, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hij : i ≤ j := le_of_not_gt (fun h => hj (Finset.mem_Iio.mpr h))
    have hxj := hx hij
    simp [f, max_eq_right hxj, max_eq_right (hl.trans hxj)]
  have hSmall : ∑ j ∈ Finset.Iio i, f j ≤ (i.val : ℝ) * (x i-l) := by
    calc
      _ ≤ ∑ _j ∈ Finset.Iio i, (x i-l) := by
        apply Finset.sum_le_sum
        intro j _
        exact max_increment_le _ _ _ hl
      _ = _ := by simp [Fin.card_Iio, nsmul_eq_mul] <;> ring
  rw [hRestrict] at hSmall
  simpa only [hingeValue, f, Finset.sum_sub_distrib] using hSmall

theorem ordered_break_gap {n : ℕ} (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (c d A B : ℝ)
    (hBand : ∀ t, -A ≤ (c + hingeValue x t) - (d + hingeValue y t) ∧
      (c + hingeValue x t) - (d + hingeValue y t) ≤ B)
    (i : Fin n) (hxy : x i ≤ y i) : y i - x i ≤ A+B := by
  have hX := hinge_increment_lower x hx i (y i) hxy
  have hY := hinge_increment_upper y hy i (x i) hxy
  have hLower := (hBand (x i)).1
  have hUpper := (hBand (y i)).2
  nlinarith

/-- Uniform vertical error bounds control all sorted break locations,
    including repeated breaks. This supplies the counting-by-slope step in
    the source root-radius argument without a root-motion premise. -/
theorem sorted_breaks_stable {n : ℕ} (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (c d A B : ℝ)
    (hBand : ∀ t, -A ≤ (c + hingeValue x t) - (d + hingeValue y t) ∧
      (c + hingeValue x t) - (d + hingeValue y t) ≤ B) :
    ∀ i, |x i-y i| ≤ A+B := by
  intro i
  by_cases hxy : x i ≤ y i
  · have h := ordered_break_gap x y hx hy c d A B hBand i hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · have hyx : y i ≤ x i := le_of_not_ge hxy
    have hReverse : ∀ t, -B ≤ (d + hingeValue y t) - (c + hingeValue x t) ∧
        (d + hingeValue y t) - (c + hingeValue x t) ≤ A := by
      intro t
      have h := hBand t
      constructor <;> linarith
    have h := ordered_break_gap y x hy hx d c B A hReverse i hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith

end NLATropicalRadiusComparison

end
