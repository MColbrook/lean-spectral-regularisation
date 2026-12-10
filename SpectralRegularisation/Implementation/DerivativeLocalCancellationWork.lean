module

public import SpectralRegularisation.Implementation.DerivativeLocalNumericsWork
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! AI finite cancellation contradiction, using exact source2d scaling.
These are coefficient algebra statements, not derivative root-existence oracles. -/
namespace NLADerivativeLocalCancellation
open scoped BigOperators
open NLADerivativeLocalNumerics

theorem cancellation_impossible (d : ℕ) (hd : 0 < d) (A H : ℕ → ℂ)
    (hA : A 0≠0) (hH : H 0=1)
    (hCancel : ∑ r ∈ Finset.range (d+1), A r*H r=0)
    (hTerm : ∀ r, r ≤ d → ‖A r*H r‖ ≤ ‖A 0‖*(d.choose r : ℝ)*(1/(2*(d:ℝ)))^r) : False := by
  have hsum : (∑ r ∈ Finset.range d, A (r+1)*H (r+1))= -A 0 := by
    rw [Finset.sum_range_succ'] at hCancel
    simp only [hH,mul_one] at hCancel
    linear_combination hCancel
  let tail : ℝ := ∑ r ∈ Finset.range d, (d.choose (r+1):ℝ)*(1/(2*(d:ℝ)))^(r+1)
  have hnorm : ‖A 0‖ ≤ ‖A 0‖*tail := by
    calc
      ‖A 0‖ = ‖∑ r ∈ Finset.range d, A (r+1)*H (r+1)‖ := by rw [hsum,norm_neg]
      _ ≤ ∑ r ∈ Finset.range d, ‖A (r+1)*H (r+1)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range d, ‖A 0‖*(d.choose (r+1):ℝ)*(1/(2*(d:ℝ)))^(r+1) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hTerm (r+1) (Nat.le_of_lt_succ (by simpa using Nat.succ_le_iff.mpr (Finset.mem_range.mp hr)))
      _ = ‖A 0‖*tail := by
        dsimp [tail]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
  have ht : tail < 1 := finite_binomial_tail_lt_one d hd
  have hp : 0 < ‖A 0‖ := norm_pos_iff.mpr hA
  have hlt : ‖A 0‖*tail < ‖A 0‖ := by nlinarith
  linarith

end NLADerivativeLocalCancellation
