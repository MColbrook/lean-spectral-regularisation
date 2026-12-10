module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! AI finite bounds for the derivative local-capture contradiction.
Exact source radius2d, no exponential estimate or asymptotic premise. -/
namespace NLADerivativeLocalNumerics
open scoped BigOperators

theorem choose_scaled_le_half_pow (d r : ℕ) (hd : 0 < d) :
    (d.choose r : ℝ)*(1/(2*(d:ℝ)))^r ≤ (1/2:ℝ)^r := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : (d.choose r : ℝ) ≤ (d:ℝ)^r := by exact_mod_cast Nat.choose_le_pow d r
  calc
    (d.choose r : ℝ)*(1/(2*(d:ℝ)))^r ≤ (d:ℝ)^r*(1/(2*(d:ℝ)))^r :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg (by positivity) _)
    _ = (1/2:ℝ)^r := by
      rw [← mul_pow]
      congr 1
      field_simp

theorem finite_half_sum (d : ℕ) :
    (∑ r ∈ Finset.range d, (1/2:ℝ)^(r+1))=1-(1/2:ℝ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [pow_succ]
    ring

theorem finite_half_sum_lt_one (d : ℕ) :
    (∑ r ∈ Finset.range d, (1/2:ℝ)^(r+1))<1 := by
  rw [finite_half_sum]
  have hp : 0 < (1/2:ℝ)^d := pow_pos (by norm_num) _
  linarith

theorem finite_binomial_tail_lt_one (d : ℕ) (hd : 0 < d) :
    (∑ r ∈ Finset.range d, (d.choose (r+1) : ℝ)*(1/(2*(d:ℝ)))^(r+1))<1 := by
  exact lt_of_le_of_lt (Finset.sum_le_sum fun r hr => choose_scaled_le_half_pow d (r+1) hd)
    (finite_half_sum_lt_one d)

end NLADerivativeLocalNumerics
