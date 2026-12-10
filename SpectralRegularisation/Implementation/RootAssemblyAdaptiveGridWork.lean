module


public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section

namespace NLARootAssemblyAdaptiveGrid

open scoped BigOperators

/-- This interval describes the marked integer points mathematically.
The manuscript's algorithm computes these endpoints by comparisons on the finite grid. -/
noncomputable def integerWindow (x R : ℝ) : Finset ℤ :=
  Finset.Icc ⌈x - R⌉ ⌊x + R⌋

theorem mem_integerWindow {a : ℤ} {x R : ℝ} :
    a ∈ integerWindow x R ↔ |(a : ℝ) - x| ≤ R := by
  simp only [integerWindow, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem card_integerWindow_le (x R : ℝ) (hR : 1 ≤ R) :
    ((integerWindow x R).card : ℝ) ≤ 5 * R := by
  by_cases h : ⌈x - R⌉ ≤ ⌊x + R⌋ + 1
  · have hc := Int.card_Icc_of_le _ _ h
    have hcr : ((integerWindow x R).card : ℝ) = (⌊x + R⌋ : ℤ) + 1 - (⌈x - R⌉ : ℤ) := by
      exact_mod_cast hc
    linarith [Int.floor_le (x + R), Int.le_ceil (x - R)]
  · have he : integerWindow x R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he]
    simp
    linarith

/-- An unmarked bounded lattice point exists for any centers and row-dependent
radii whose total square-counting bound is smaller than the candidate grid. -/
theorem exists_unmarked {p ell q : ℕ} (x y : Fin p → Fin ell → ℝ)
    (R : Fin p → ℝ) (hR : ∀ i, 1 ≤ R i)
    (hbudget : 25 * (ell : ℝ) * (∑ i, R i ^ 2) < (2 * (q : ℝ) + 1) ^ 2) :
    ∃ a b : ℤ, -(q : ℤ) ≤ a ∧ a ≤ q ∧ -(q : ℤ) ≤ b ∧ b ≤ q ∧
      ∀ i j, R i < max (|(a : ℝ) - x i j|) (|(b : ℝ) - y i j|) := by
  classical
  let marks := fun ij : Fin p × Fin ell =>
    integerWindow (x ij.1 ij.2) (R ij.1) ×ˢ integerWindow (y ij.1 ij.2) (R ij.1)
  let marked := Finset.univ.biUnion marks
  let side : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)
  let grid := side ×ˢ side
  have hside : (side.card : ℤ) = 2 * (q : ℤ) + 1 := by
    calc (side.card : ℤ) = (q : ℤ) + 1 - (-(q : ℤ)) := Int.card_Icc_of_le _ _ (by omega)
         _ = _ := by ring
  have hgrid : (grid.card : ℝ) = (2 * (q : ℝ) + 1) ^ 2 := by
    have hside' : (side.card : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hside
    simp only [grid, Finset.card_product, Nat.cast_mul, hside', pow_two]
  have hmark (ij : Fin p × Fin ell) : ((marks ij).card : ℝ) ≤ 25 * R ij.1 ^ 2 := by
    simp only [marks, Finset.card_product, Nat.cast_mul]
    calc _ ≤ (5 * R ij.1) * (5 * R ij.1) :=
           mul_le_mul (card_integerWindow_le _ _ (hR ij.1)) (card_integerWindow_le _ _ (hR ij.1))
             (Nat.cast_nonneg _) (by linarith [hR ij.1])
         _ = _ := by ring
  have htot : (marked.card : ℝ) ≤ 25 * (ell : ℝ) * (∑ i, R i ^ 2) := by
    calc (marked.card : ℝ) ≤ ((∑ ij, (marks ij).card : ℕ) : ℝ) := by
           exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := marks))
         _ = ∑ ij, ((marks ij).card : ℝ) := by push_cast; rfl
         _ ≤ ∑ ij : Fin p × Fin ell, 25 * (R ij.1) ^ 2 := Finset.sum_le_sum fun ij _ => hmark ij
         _ = _ := by
           rw [Fintype.sum_prod_type]
           simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
           simp_rw [← mul_assoc, ← Finset.mul_sum]
           ring
  have hn : marked.card < grid.card := by
    exact_mod_cast (htot.trans_lt (hbudget.trans_eq hgrid.symm))
  obtain ⟨⟨a,b⟩, hgridmem, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hgridmem
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
  refine ⟨a,b,ha₁,ha₂,hb₁,hb₂,?_⟩
  intro i j
  by_contra! hmax
  apply hmiss
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j), Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact mem_integerWindow.mpr ((max_le_iff.mp hmax).1)
  · exact mem_integerWindow.mpr ((max_le_iff.mp hmax).2)


/-- After multiplication by the number of trailing eigenvalues, each
row-dependent squared radius costs at most the uniform term plus the
gap-squared term. This avoids division by the trailing block order. -/
theorem scaled_radius_budget {p ell n : ℕ} (hn : p + ell = n) (he : 0 < ell)
    (σ τ : Fin p → ℝ) (t : ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hτ : ∀ i, σ i ≤ τ i ∧ τ i ≤ 2 * σ i)
    (ht : Real.sqrt ell ≤ t) (hs : (∑ i, σ i ^ 2) ≤ 64) :
    25 * (ell : ℝ) * (∑ i, (max 1 (2 * n * τ i / t)) ^ 2) <
      (2 * ((256 * n : ℕ) : ℝ) + 1) ^ 2 := by
  have her : (0 : ℝ) < ell := by exact_mod_cast he
  have htpos := lt_of_lt_of_le (Real.sqrt_pos.mpr her) ht
  have hr (i : Fin p) :
      (ell : ℝ) * (max 1 (2 * n * τ i / t)) ^ 2 ≤
        ell + 16 * n ^ 2 * σ i ^ 2 := by
    rcases le_total (2 * n * τ i / t) 1 with h | h
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg (σ i))]
    · rw [max_eq_right h]
      have hτn := (hσ i).trans (hτ i).1
      have hσn := hσ i
      have htop : 2 * (n : ℝ) * τ i ≤ 4 * n * σ i := by
        nlinarith [mul_le_mul_of_nonneg_left (hτ i).2 (Nat.cast_nonneg (α := ℝ) n)]
      have hprod : (2 * n * τ i / t) * Real.sqrt ell ≤ 4 * n * σ i := by
        rw [div_mul_eq_mul_div, div_le_iff₀ htpos]
        exact mul_le_mul htop ht (Real.sqrt_nonneg _) (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity) hprod 2
      rw [mul_pow, Real.sq_sqrt her.le] at hpow
      nlinarith only [hpow, her]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hp' : (p : ℝ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
  have he' : (ell : ℝ) ≤ n := by exact_mod_cast (show ell ≤ n by omega)
  have hpe := mul_le_mul hp' he' (Nat.cast_nonneg ell) (Nat.cast_nonneg n)
  have hs' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16 * (n : ℝ) ^ 2)
  push_cast
  nlinarith only [hsum, hs', hpe, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]


/-- The exact shift grid and adaptive separation of the manuscript,
eq. `assembly-adaptive-gap`. The coordinates are integers of absolute value
at most 256n. The mathematical selection theorem does not count RAM steps. -/
theorem exists_adaptive_shift {p ell n : ℕ} (hn : p + ell = n) (he : 0 < ell)
    (v : Fin p → ℂ) (μ : Fin ell → ℂ) (σ τ : Fin p → ℝ) (t δ : ℝ)
    (hδ : 0 < δ) (hσ : ∀ i, 0 ≤ σ i) (hτ : ∀ i, σ i ≤ τ i ∧ τ i ≤ 2 * σ i)
    (ht : Real.sqrt ell ≤ t) (ht' : t ≤ 2 * Real.sqrt ell) (hs : (∑ i, σ i ^ 2) ≤ 64) :
    ∃ a b : ℤ, |a| ≤ (256 : ℤ) * n ∧ |b| ≤ (256 : ℤ) * n ∧
      let γ := δ / (1048576 * n)
      let z : ℂ := ⟨γ * a, γ * b⟩
      ‖z‖ < δ / 1024 ∧ ∀ i j,
        δ / 1048576 * max (1 / (n : ℝ)) (σ i / Real.sqrt ell) ≤ ‖v i - (μ j + z)‖ := by
  let γ : ℝ := δ / (1048576 * n)
  let R := fun i => max 1 (2 * n * τ i / t)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hepos : (0 : ℝ) < ell := by exact_mod_cast he
  have hspos := Real.sqrt_pos.mpr hepos
  have htpos := hspos.trans_le ht
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hscale : γ * n = δ / 1048576 := by dsimp [γ]; field_simp
  obtain ⟨a,b,ha₁,ha₂,hb₁,hb₂,havoid⟩ := exists_unmarked
    (fun i j => ((v i).re - (μ j).re) / γ)
    (fun i j => ((v i).im - (μ j).im) / γ)
    R (fun i => le_max_left _ _) (scaled_radius_budget hn he σ τ t hσ hτ ht hs)
  have ha : |a| ≤ (256 : ℤ) * n := by exact_mod_cast (abs_le.mpr ⟨ha₁,ha₂⟩)
  have hb : |b| ≤ (256 : ℤ) * n := by exact_mod_cast (abs_le.mpr ⟨hb₁,hb₂⟩)
  let z : ℂ := ⟨γ * a, γ * b⟩
  refine ⟨a,b,ha,hb,?_,?_⟩
  · change ‖z‖ < δ / 1024
    have har : |(a : ℝ)| ≤ 256 * (n : ℝ) := by exact_mod_cast ha
    have hbr : |(b : ℝ)| ≤ 256 * (n : ℝ) := by exact_mod_cast hb
    have hz := Complex.norm_le_abs_re_add_abs_im z
    change ‖z‖ ≤ |γ * a| + |γ * b| at hz
    simp only [abs_mul, abs_of_pos hγ] at hz
    nlinarith only [hz, mul_le_mul_of_nonneg_left har hγ.le,
      mul_le_mul_of_nonneg_left hbr hγ.le, hscale, hδ]
  · intro i j
    change δ / 1048576 * max (1 / (n : ℝ)) (σ i / Real.sqrt ell) ≤ ‖v i - (μ j + z)‖
    have hcoord (a c : ℝ) : γ * |a - c / γ| = |c - γ * a| := by
      calc γ * |a - c / γ| = |γ * (a - c / γ)| := by rw [abs_mul, abs_of_pos hγ]
           _ = |-(c - γ * a)| := by congr 1; field_simp; ring
           _ = _ := abs_neg _
    have hlower : δ / 1048576 * max (1 / (n : ℝ)) (σ i / Real.sqrt ell) ≤ γ * R i := by
      rw [← hscale, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hγ.le
      rcases le_total (1 / (n : ℝ)) (σ i / Real.sqrt ell) with h | h
      · rw [max_eq_right h]
        have hdist : σ i / Real.sqrt ell ≤ 2 * τ i / t := by
          apply (div_le_div_iff₀ hspos htpos).mpr
          calc σ i * t ≤ σ i * (2 * Real.sqrt ell) :=
                 mul_le_mul_of_nonneg_left ht' (hσ i)
               _ ≤ 2 * τ i * Real.sqrt ell := by
                 nlinarith [mul_le_mul_of_nonneg_right (hτ i).1 hspos.le]
        calc (n : ℝ) * (σ i / Real.sqrt ell) ≤ n * (2 * τ i / t) := by gcongr
             _ = 2 * n * τ i / t := by ring
             _ ≤ R i := le_max_right _ _
      · rw [max_eq_left h, show (n : ℝ) * (1 / n) = 1 by field_simp]
        exact le_max_left _ _
    have hm := mul_lt_mul_of_pos_left (havoid i j) hγ
    conv at hm => rhs; rw [mul_max_of_nonneg _ _ hγ.le]
    rw [hcoord, hcoord] at hm
    apply hlower.trans (hm.le.trans _)
    apply max_le
    · simpa only [Complex.sub_re, Complex.add_re, z, sub_add_eq_sub_sub]
        using Complex.abs_re_le_norm (v i - (μ j + z))
    · simpa only [Complex.sub_im, Complex.add_im, z, sub_add_eq_sub_sub]
        using Complex.abs_im_le_norm (v i - (μ j + z))

end NLARootAssemblyAdaptiveGrid
