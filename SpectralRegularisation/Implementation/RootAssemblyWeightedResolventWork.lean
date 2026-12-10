module


public import SpectralRegularisation.Implementation.RootAssemblyGapPackingWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyWeightedResolvent

open scoped BigOperators

/-- A shell of positive radius around μ contains only σ_i-separated centers.
Rescale the shell to outer radius two and reuse the disjoint-area bound.
Using the half-gap disks yields 8 in place of the manuscript's 12. -/
theorem shell_sum {p : ℕ} (s : Finset (Fin p)) (v : Fin p → ℂ) (σ : Fin p → ℝ)
    (μ : ℂ) (r : ℝ) (hr : 0 < r) (hσ : ∀ i, 0 ≤ σ i)
    (hpair : ∀ i j, i ≠ j → σ i ≤ dist (v i) (v j))
    (hd : ∀ i ∈ s, r ≤ ‖v i - μ‖ ∧ ‖v i - μ‖ ≤ 2 * r)
    (hnear : ∀ i ∈ s, σ i ≤ 2 * ‖v i - μ‖) :
    (∑ i ∈ s, σ i / ‖v i - μ‖) ≤ 8 * Real.sqrt s.card := by
  classical
  let e := (Fintype.equivFin ↥s).symm
  let w := fun i => (v (e i).val - μ) / (r : ℂ)
  let t := fun i => σ (e i).val / r
  have hrn : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
  have pack := NLARootAssemblyGapPacking.gap_packing (n := Fintype.card ↥s) le_rfl w t
    (fun i => div_nonneg (hσ _) hr.le)
    (fun i => (div_le_iff₀ hr).mpr (by linarith [hnear _ (e i).property, (hd _ (e i).property).2]))
    (fun i => by simpa only [w,norm_div,hrn] using (div_le_iff₀ hr).mpr (hd _ (e i).property).2)
    (fun i j hij => by
      have ht := hpair (e i).val (e j).val (fun h => hij (e.injective (Subtype.ext h)))
      change σ (e i).val / r ≤ dist ((v (e i).val - μ) / (r : ℂ)) ((v (e j).val - μ) / (r : ℂ))
      rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div, hrn, ← dist_eq_norm]
      exact div_le_div_of_nonneg_right ht hr.le)
  calc (∑ i ∈ s, σ i / ‖v i - μ‖) ≤ ∑ i ∈ s, σ i / r := by
         exact Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (hσ i) hr (hd i hi).1
       _ = ∑ i, t i := by
         rw [← Finset.sum_coe_sort]
         exact (e.sum_comp (fun i : s => σ i.val / r)).symm
       _ ≤ _ := by simpa using pack.2.1

/-- Every distance between the smallest radius and the upper cutoff has a
dyadic shell with index strictly below K. -/
theorem exists_dyadic_shell (K : ℕ) (γ d : ℝ) (_hγ : 0 < γ)
    (hlo : γ ≤ d) (hhi : d < γ * 2 ^ K) :
    ∃ k < K, γ * 2 ^ k ≤ d ∧ d < 2 * (γ * 2 ^ k) := by
  induction K with
  | zero => simp at hhi; linarith
  | succ K ih =>
    by_cases h : d < γ * 2 ^ K
    · obtain ⟨k,hk,hl,hu⟩ := ih h
      exact ⟨k, by omega, hl, hu⟩
    · exact ⟨K, by omega, le_of_not_gt h, by simpa only [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hhi⟩


/-- Summing the individual shell estimates loses only a square root of the
number of shells, by Cauchy–Schwarz on their actual finite populations. -/
theorem away_from_nearest {p K : ℕ} (s : Finset (Fin p)) (v : Fin p → ℂ)
    (σ : Fin p → ℝ) (μ : ℂ) (γ : ℝ) (hγ : 0 < γ) (hσ : ∀ i, 0 ≤ σ i)
    (hpair : ∀ i j, i ≠ j → σ i ≤ dist (v i) (v j))
    (hnear : ∀ i ∈ s, σ i ≤ 2 * ‖v i - μ‖)
    (hd : ∀ i ∈ s, γ ≤ ‖v i - μ‖ ∧ ‖v i - μ‖ < γ * 2 ^ K) :
    (∑ i ∈ s, σ i / ‖v i - μ‖) ≤ 8 * Real.sqrt ((K : ℝ) * s.card) := by
  classical
  have ex (i : Fin p) (hi : i ∈ s) := exists_dyadic_shell K _ _ hγ (hd i hi).1 (hd i hi).2
  let f := fun i => if h : i ∈ s then (ex i h).choose else 0
  let shell := fun k => s.filter (fun i => f i = k)
  have hf (i : Fin p) (hi : i ∈ s) : f i < K ∧ γ * 2 ^ f i ≤ ‖v i - μ‖ ∧
      ‖v i - μ‖ < 2 * (γ * 2 ^ f i) := by simpa [f,hi] using (ex i hi).choose_spec
  have hmap : (s : Set (Fin p)).MapsTo f (Finset.range K) := fun i hi => Finset.mem_range.mpr (hf i hi).1
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hcard' : ∑ k ∈ Finset.range K, ((shell k).card : ℝ) = s.card := by
    exact_mod_cast hcard.symm
  have hper (k : ℕ) : (∑ i ∈ shell k, σ i / ‖v i - μ‖) ≤ 8 * Real.sqrt (shell k).card := by
    apply shell_sum (shell k) v σ μ (γ * 2 ^ k) (by positivity) hσ hpair
    · intro i hi
      obtain ⟨his,hik⟩ := Finset.mem_filter.mp hi
      simpa only [← hik] using And.intro (hf i his).2.1 (hf i his).2.2.le
    · exact fun i hi => hnear i (Finset.mem_filter.mp hi).1
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
    (f := fun k => Real.sqrt ((shell k).card : ℝ))
  simp only [Real.sq_sqrt (Nat.cast_nonneg _), Finset.card_range, hcard'] at hcs
  have hsqrt : (∑ k ∈ Finset.range K, Real.sqrt ((shell k).card : ℝ)) ≤
      Real.sqrt ((K : ℝ) * s.card) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  calc (∑ i ∈ s, σ i / ‖v i - μ‖) = ∑ k ∈ Finset.range K, ∑ i ∈ shell k, σ i / ‖v i - μ‖ :=
          (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.range K) (g := f)
            (fun i hi => hmap hi) _).symm
       _ ≤ ∑ k ∈ Finset.range K, 8 * Real.sqrt (shell k).card :=
          Finset.sum_le_sum fun k _ => hper k
       _ ≤ _ := by rw [← Finset.mul_sum]; gcongr

/-- Source eq. `assembly-weighted-resolvent`, including the nearest pole.
The logarithmic budget hypotheses state exactly the lower power-of-two bound
from the ceiling defining L and the manuscript's shell-count inequality. -/
theorem weighted_resolvent {p ell n L : ℕ} (hp : p ≤ n) (hn : 0 < n) (he : 0 < ell)
    (v : Fin p → ℂ) (σ : Fin p → ℝ) (μ : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hσ : ∀ i, 0 ≤ σ i) (hpair : ∀ i j, i ≠ j → σ i ≤ dist (v i) (v j))
    (hadapt : ∀ i, δ / 1048576 * max (1 / (n : ℝ)) (σ i / Real.sqrt ell) ≤ ‖v i - μ‖)
    (hmax : ∀ i, ‖v i - μ‖ < 8) (hLpow : 64 * (n : ℝ) ≤ δ * 2 ^ L)
    (hL : L + 17 ≤ 3 * L) :
    (∑ i, σ i / ‖v i - μ‖) ≤ 1048576 * Real.sqrt ell / δ + 21 * Real.sqrt ((n : ℝ) * L) := by
  classical
  by_cases hp0 : p = 0
  · subst p
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have : NeZero p := ⟨hp0⟩
  let γ : ℝ := δ / (1048576 * n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hspos : 0 < Real.sqrt ell := Real.sqrt_pos.mpr (by exact_mod_cast he)
  have hlo (i : Fin p) : γ ≤ ‖v i - μ‖ := by
    calc γ = δ / 1048576 * (1 / n) := by dsimp [γ]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (hadapt i)
  have hhi : 8 ≤ γ * 2 ^ (L+17) := by
    rw [pow_add]
    dsimp [γ]
    norm_num
    field_simp
    linarith only [hLpow]
  obtain ⟨star, hstar, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => ‖v i - μ‖)
    Finset.univ_nonempty
  let s := Finset.univ.erase star
  have hnear (i : Fin p) (hi : i ∈ s) : σ i ≤ 2 * ‖v i - μ‖ := by
    have cmp := hmin i (Finset.mem_univ i)
    have htri := dist_triangle (v i) μ (v star)
    rw [dist_comm μ (v star)] at htri
    simp only [dist_eq_norm] at htri
    linarith [hpair i star (Finset.mem_erase.mp hi).1, show dist (v i) (v star) =
      ‖v i - v star‖ from dist_eq_norm _ _]
  have hrest := away_from_nearest (K := L+17) s v σ μ γ hγ hσ hpair hnear
    (fun i _ => ⟨hlo i,(hmax i).trans_le hhi⟩)
  have hsc : (s.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ s).trans (by simpa using hp)
  have hsl : ((L + 17 : ℕ) : ℝ) ≤ 3 * L := by exact_mod_cast hL
  have hbudget : 8 * Real.sqrt (((L + 17 : ℕ) : ℝ) * s.card) ≤
      21 * Real.sqrt ((n : ℝ) * L) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((L + 17 : ℕ) : ℝ) * s.card),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n : ℝ) * L)]
    nlinarith only [mul_le_mul hsl hsc (Nat.cast_nonneg (α := ℝ) _) (by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) L)]
  have hstarpos := hγ.trans_le (hlo star)
  have hw := (mul_le_mul_of_nonneg_left (le_max_right (1 / (n : ℝ)) _) (by positivity)).trans
    (hadapt star)
  rw [← mul_div_assoc, div_le_iff₀ hspos] at hw
  have hhead : σ star / ‖v star - μ‖ ≤ 1048576 * Real.sqrt ell / δ := by
    apply (div_le_div_iff₀ hstarpos hδ).mpr
    nlinarith only [hw]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ star)]
  exact (add_le_add (hrest.trans hbudget) hhead).trans_eq (add_comm _ _)

end NLARootAssemblyWeightedResolvent

end
