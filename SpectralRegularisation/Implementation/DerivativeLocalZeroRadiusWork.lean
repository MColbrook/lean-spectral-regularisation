module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! AI zero-radius boundary of manuscript local derivative capture.
Root occurrences may coincide, and no nonzero radius is assumed. -/
noncomputable section
namespace NLADerivativeLocalZeroRadius
open scoped BigOperators

theorem root_iterate_of_power_dvd (p : Polynomial ℂ) (l : ℕ) (c : ℂ)
    (h : (Polynomial.X-Polynomial.C c)^(l+1) ∣ p) :
    ((Polynomial.derivative)^[l] p).IsRoot c := by
  apply Polynomial.dvd_iff_isRoot.mp
  have hd := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd l h
  simpa using hd

theorem root_iterate_of_zero_radius_factors (p s : Polynomial ℂ) (l : ℕ)
    (a : Fin (l+1) → ℂ) (c : ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hRadius : ∀ i, ‖a i-c‖ ≤ 0) :
    ((Polynomial.derivative)^[l] p).IsRoot c := by
  have ha : ∀ i, a i=c := by
    intro i
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hRadius i) (norm_nonneg _)))
  apply root_iterate_of_power_dvd p l c
  refine ⟨s,?_⟩
  simpa only [ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hFactor

theorem local_capture_radius_zero (p s : Polynomial ℂ) (l : ℕ)
    (a : Fin (l+1) → ℂ) (c : ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hRadius : ∀ i, ‖a i-c‖ ≤ 0) :
    ∃ z : ℂ, ((Polynomial.derivative)^[l] p).IsRoot z ∧ ‖z-c‖ ≤ 0 := by
  refine ⟨c,root_iterate_of_zero_radius_factors p s l a c hFactor hRadius,?_⟩
  simp

end NLADerivativeLocalZeroRadius
end
