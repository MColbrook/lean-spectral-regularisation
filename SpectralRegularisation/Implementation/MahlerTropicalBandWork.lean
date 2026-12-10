module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace NLAMahlerTropicalBand

open Polynomial
open scoped BigOperators

/-- Mathlib's Mahler measure and coefficient sup norm differ by explicit
    degree-dependent factors. No analytically evaluated quantity is an opcode. -/
theorem mahler_le_degree_mul_supNorm (p : ℂ[X]) :
    p.mahlerMeasure ≤ (p.natDegree + 1 : ℝ) * p.supNorm := by
  calc
    p.mahlerMeasure ≤ p.sum (fun _ a => ‖a‖) := p.mahlerMeasure_le_sum_norm_coeff
    _ = ∑ i ∈ p.support, ‖p.coeff i‖ := rfl
    _ ≤ ∑ _i ∈ p.support, p.supNorm := by
      apply Finset.sum_le_sum
      intro i _
      exact p.le_supNorm i
    _ = (p.support.card : ℝ) * p.supNorm := by simp [nsmul_eq_mul]
    _ ≤ (p.natDegree + 1 : ℝ) * p.supNorm := by
      apply mul_le_mul_of_nonneg_right _ p.supNorm_nonneg
      exact_mod_cast p.card_supp_le_succ_natDegree

theorem supNorm_le_two_pow_mul_mahler (p : ℂ[X]) :
    p.supNorm ≤ (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  calc
    p.supNorm = ‖p.coeff i‖ := hi
    _ ≤ (p.natDegree.choose i : ℝ) * p.mahlerMeasure :=
      p.norm_coeff_le_choose_mul_mahlerMeasure i
    _ ≤ (2 : ℝ) ^ p.natDegree * p.mahlerMeasure := by
      apply mul_le_mul_of_nonneg_right _ p.mahlerMeasure_nonneg
      exact_mod_cast Nat.choose_le_two_pow p.natDegree i

theorem log_coefficient_band (p : ℂ[X]) (hp : p ≠ 0) :
    -Real.log (p.natDegree + 1 : ℝ) ≤ Real.log p.supNorm - Real.log p.mahlerMeasure ∧
      Real.log p.supNorm - Real.log p.mahlerMeasure ≤ (p.natDegree : ℝ) * Real.log 2 := by
  have hS : 0 < p.supNorm := lt_of_le_of_ne p.supNorm_nonneg (by
    intro h
    exact hp (p.supNorm_eq_zero_iff.mp h.symm))
  have hM := p.mahlerMeasure_pos_of_ne_zero hp
  have hN : 0 < (p.natDegree + 1 : ℝ) := by positivity
  have hL := Real.log_le_log hM (mahler_le_degree_mul_supNorm p)
  have hU := Real.log_le_log hS (supNorm_le_two_pow_mul_mahler p)
  rw [Real.log_mul hN.ne' hS.ne'] at hL
  rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hM.ne',
    Real.log_pow] at hU
  constructor <;> linarith

/-- A factored polynomial retaining every root with its multiplicity. -/
def rootProduct {n : ℕ} (c : ℂ) (z : Fin n → ℂ) : ℂ[X] :=
  C c * ∏ j, (X - C (z j))

theorem scaled_rootProduct (n : ℕ) (c : ℂ) (z : Fin n → ℂ) (r : ℝ) :
    (rootProduct c z).comp (C (r : ℂ) * X) =
      C c * ∏ j, (C (r : ℂ) * X - C (z j)) := by
  simp [rootProduct, Polynomial.mul_comp, Polynomial.prod_comp]

theorem mahler_scaled_rootProduct {n : ℕ} (c : ℂ) (z : Fin n → ℂ)
    (r : ℝ) (hr : 0 < r) :
    ((rootProduct c z).comp (C (r : ℂ) * X)).mahlerMeasure =
      ‖c‖ * ∏ j, max r ‖z j‖ := by
  rw [scaled_rootProduct]
  simp only [Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const]
  congr 1
  have hprod : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (C (r : ℂ) * X - C (z j))).mahlerMeasure =
        ∏ j ∈ s, max r ‖z j‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.mahlerMeasure_mul, ih, Finset.prod_insert ha]
      congr 1
      rw [sub_eq_add_neg, ← C_neg,
        Polynomial.mahlerMeasure_C_mul_X_add_C (by exact_mod_cast hr.ne')]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simpa using hprod Finset.univ

theorem log_max_positive (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Real.log (max r s) = max (Real.log r) (Real.log s) := by
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs, max_eq_right (Real.log_le_log hr hrs)]
  · rw [max_eq_left hsr, max_eq_left (Real.log_le_log hs hsr)]

/-- The Jensen/Mahler graph is a sum of hinges in logarithmic radius.
    Nonzero roots are exactly the branch obtained after stripping zero roots. -/
theorem log_mahler_scaled_rootProduct {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (r : ℝ) (hr : 0 < r) :
    Real.log (((rootProduct c z).comp (C (r : ℂ) * X)).mahlerMeasure) =
      Real.log ‖c‖ + ∑ j, max (Real.log r) (Real.log ‖z j‖) := by
  rw [mahler_scaled_rootProduct c z r hr,
    Real.log_mul (norm_ne_zero_iff.mpr hc)
      (Finset.prod_ne_zero_iff.mpr (by intro j _; exact (lt_of_lt_of_le hr (le_max_left _ _)).ne')),
    Real.log_prod (by intro j _; exact (lt_of_lt_of_le hr (le_max_left _ _)).ne')]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact log_max_positive r ‖z j‖ hr (norm_pos_iff.mpr (hz j))

theorem natDegree_scaled_rootProduct {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (r : ℝ) (hr : 0 < r) :
    ((rootProduct c z).comp (C (r : ℂ) * X)).natDegree = n := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hlin : ∀ j, (C (r : ℂ) * X - C (z j) : ℂ[X]).natDegree = 1 := by
    intro j
    rw [sub_eq_add_neg, ← C_neg, Polynomial.natDegree_linear hrC]
  have hne : ∀ j, (C (r : ℂ) * X - C (z j) : ℂ[X]) ≠ 0 := by
    intro j h
    have := hlin j
    simp [h] at this
  rw [scaled_rootProduct, Polynomial.natDegree_C_mul hc,
    Polynomial.natDegree_prod _ _ (fun j _ => hne j)]
  simp_rw [hlin]
  simp

theorem scaled_rootProduct_ne_zero {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (r : ℝ) (hr : 0 < r) :
    (rootProduct c z).comp (C (r : ℂ) * X) ≠ 0 := by
  have hM : 0 < ((rootProduct c z).comp (C (r : ℂ) * X)).mahlerMeasure := by
    rw [mahler_scaled_rootProduct c z r hr]
    exact mul_pos (norm_pos_iff.mpr hc)
      (Finset.prod_pos (fun j _ => lt_of_lt_of_le hr (le_max_left _ _)))
  intro h
  simp [h] at hM

/-- The actual coefficient maximum of p(exp(t)X) lies in the source's vertical
    band around the root hinge graph. Every listed root, including repeats,
    contributes one term. Zero roots are stripped before this interface. -/
theorem root_coefficient_log_band {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (t : ℝ) :
    -Real.log (n + 1 : ℝ) ≤
      Real.log (((rootProduct c z).comp (C (Real.exp t : ℂ) * X)).supNorm) -
        (Real.log ‖c‖ + ∑ j, max t (Real.log ‖z j‖)) ∧
      Real.log (((rootProduct c z).comp (C (Real.exp t : ℂ) * X)).supNorm) -
        (Real.log ‖c‖ + ∑ j, max t (Real.log ‖z j‖)) ≤ (n : ℝ) * Real.log 2 := by
  have h := log_coefficient_band _ (scaled_rootProduct_ne_zero c hc z _ (Real.exp_pos t))
  rw [natDegree_scaled_rootProduct c hc z _ (Real.exp_pos t),
    log_mahler_scaled_rootProduct c hc z hz _ (Real.exp_pos t), Real.log_exp] at h
  exact h

theorem scaled_coefficient_norm (p : ℂ[X]) (t : ℝ) (j : ℕ) :
    ‖(p.comp (C (Real.exp t : ℂ) * X)).coeff j‖ = ‖p.coeff j‖ * Real.exp t ^ j := by
  simp [Polynomial.comp_C_mul_X_coeff, Complex.norm_mul, Complex.norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]

theorem log_scaled_nonzero_coefficient (p : ℂ[X]) (t : ℝ) (j : ℕ)
    (hj : p.coeff j ≠ 0) :
    Real.log ‖(p.comp (C (Real.exp t : ℂ) * X)).coeff j‖ =
      Real.log ‖p.coeff j‖ + (j : ℝ) * t := by
  rw [scaled_coefficient_norm, Real.log_mul (norm_ne_zero_iff.mpr hj)
    (pow_ne_zero _ (Real.exp_ne_zero t)), Real.log_pow, Real.log_exp]

end NLAMahlerTropicalBand

end
