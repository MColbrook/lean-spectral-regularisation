module


public import SpectralRegularisation.Implementation.RootAssemblyAdaptiveGridWork

@[expose] public section

noncomputable section
namespace NLARootAssemblyGridSelect
open NLARootAssemblyAdaptiveGrid
open scoped BigOperators

/-- The analytic implication follows the proof of
`NLARootAssemblyAdaptiveGrid.exists_adaptive_shift`. Here the two integers
are inputs, so it applies to the actual return of the RAM scan. -/
theorem selected_shift {p ell n : ℕ} (hn : p + ell = n) (he : 0 < ell)
    (v : Fin p → ℂ) (μ : Fin ell → ℂ) (σ τ : Fin p → ℝ) (t δ : ℝ)
    (hδ : 0 < δ) (hσ : ∀ i, 0 ≤ σ i) (hτ : ∀ i, σ i ≤ τ i ∧ τ i ≤ 2 * σ i)
    (ht : Real.sqrt ell ≤ t) (ht' : t ≤ 2 * Real.sqrt ell) (a b : ℤ)
    (ha : |a| ≤ (256 : ℤ)*n) (hb : |b| ≤ (256 : ℤ)*n)
    (avoid : ∀ i j,max 1 (2 * n * τ i / t) <
      max (|(a:ℝ)-((v i).re-(μ j).re)/(δ/(1048576*n))|)
          (|(b:ℝ)-((v i).im-(μ j).im)/(δ/(1048576*n))|)) :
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
  have havoid : ∀ i j,R i < max (|(a:ℝ)-((v i).re-(μ j).re)/γ|) (|(b:ℝ)-((v i).im-(μ j).im)/γ|) := avoid
  let z : ℂ := ⟨γ * a, γ * b⟩
  constructor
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

end NLARootAssemblyGridSelect
end
