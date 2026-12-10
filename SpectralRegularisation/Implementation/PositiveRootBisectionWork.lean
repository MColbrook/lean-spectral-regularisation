module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace NLAPositiveRootBisection

/-- Mathematical common-grid bisection. Its root comparison is a specification;
    an executed client must replace it by the checked integer-power comparison. -/
def bisectPoint (r : ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ := by
  classical
  exact fun k l u => match k with
  | 0 => (l,u)
  | k+1 => if r ≤ (l+u)/2 then bisectPoint r k l ((l+u)/2)
    else bisectPoint r k ((l+u)/2) u

theorem bisectPoint_range (r : ℝ) (k : ℕ) (l u : ℝ) (hlu : l ≤ u) :
    l ≤ (bisectPoint r k l u).1 ∧
      (bisectPoint r k l u).1 ≤ (bisectPoint r k l u).2 ∧
      (bisectPoint r k l u).2 ≤ u := by
  induction k generalizing l u with
  | zero => exact ⟨le_rfl,hlu,le_rfl⟩
  | succ k ih =>
    rw [bisectPoint]
    split_ifs with h
    · have hi := ih l ((l+u)/2) (by linarith)
      exact ⟨hi.1,hi.2.1,hi.2.2.trans (by linarith)⟩
    · have hi := ih ((l+u)/2) u (by linarith)
      exact ⟨(show l ≤ (l+u)/2 by linarith).trans hi.1,hi.2.1,hi.2.2⟩

theorem bisectPoint_encloses (r : ℝ) (k : ℕ) (l u : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    (bisectPoint r k l u).1 ≤ r ∧ r ≤ (bisectPoint r k l u).2 := by
  induction k generalizing l u with
  | zero => exact ⟨hl,hu⟩
  | succ k ih =>
    rw [bisectPoint]
    split_ifs with h
    · exact ih l ((l+u)/2) hl h
    · exact ih ((l+u)/2) u (le_of_lt (lt_of_not_ge h)) hu

theorem bisectPoint_width (r : ℝ) (k : ℕ) (l u : ℝ) :
    (bisectPoint r k l u).2 - (bisectPoint r k l u).1 = (u-l) / (2 : ℝ)^k := by
  induction k generalizing l u with
  | zero => simp [bisectPoint]
  | succ k ih =>
    rw [bisectPoint]
    split_ifs with h <;> rw [ih,pow_succ] <;> field_simp <;> ring

/-- A shared bisection depth gives monotone lower and upper endpoints,
    including root estimates lying exactly on a grid point. -/
theorem bisectPoint_monotone (r s : ℝ) (hrs : r ≤ s) (k : ℕ) (l u : ℝ) (hlu : l ≤ u) :
    (bisectPoint r k l u).1 ≤ (bisectPoint s k l u).1 ∧
      (bisectPoint r k l u).2 ≤ (bisectPoint s k l u).2 := by
  induction k generalizing l u with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [bisectPoint,bisectPoint]
    by_cases hr : r ≤ (l+u)/2
    · by_cases hs : s ≤ (l+u)/2
      · rw [if_pos hr,if_pos hs]
        exact ih l ((l+u)/2) (by linarith)
      · rw [if_pos hr,if_neg hs]
        have hLeft := bisectPoint_range r k l ((l+u)/2) (by linarith)
        have hRight := bisectPoint_range s k ((l+u)/2) u (by linarith)
        exact ⟨(hLeft.2.1.trans hLeft.2.2).trans hRight.1,
          hLeft.2.2.trans (hRight.1.trans hRight.2.1)⟩
    · have hs : ¬s ≤ (l+u)/2 := by intro h; exact hr (hrs.trans h)
      rw [if_neg hr,if_neg hs]
      exact ih ((l+u)/2) u (by linarith)

theorem bisectPoint_relative_width (r : ℝ) (k : ℕ) (l u ε : ℝ) (hlu : l ≤ u)
    (hε : 0 ≤ ε) (hWidth : (u-l)/(2 : ℝ)^k ≤ ε*l) :
    (bisectPoint r k l u).2 ≤ (1+ε)*(bisectPoint r k l u).1 := by
  have hRange := bisectPoint_range r k l u hlu
  have hStep := mul_le_mul_of_nonneg_left hRange.1 hε
  have hExact := bisectPoint_width r k l u
  nlinarith

theorem dyadic_bisection_relative_width (r : ℝ) (k : ℕ) (l ε : ℝ)
    (hl : 0 ≤ l) (hε : 0 ≤ ε) (hGrid : 1/(2 : ℝ)^k ≤ ε) :
    (bisectPoint r k l (2*l)).2 ≤ (1+ε)*(bisectPoint r k l (2*l)).1 := by
  apply bisectPoint_relative_width r k l (2*l) ε (by linarith) hε
  have h := mul_le_mul_of_nonneg_right hGrid hl
  convert h using 1 <;> ring

theorem enlarge_encloses (r q l u β : ℝ) (hβ : 0 < β)
    (hlq : l ≤ q) (hqu : q ≤ u) (hqr : q/β ≤ r) (hrq : r ≤ q*β) :
    l/β ≤ r ∧ r ≤ u*β := by
  exact ⟨((div_le_div_iff_of_pos_right hβ).mpr hlq).trans hqr,
    hrq.trans (mul_le_mul_of_nonneg_right hqu hβ.le)⟩

theorem enlarged_relative_width (l u β ε : ℝ) (hβ : 0 < β)
    (hWidth : u ≤ (1+ε)*l) : u*β ≤ (β^2*(1+ε))*(l/β) := by
  calc
    u*β ≤ ((1+ε)*l)*β := mul_le_mul_of_nonneg_right hWidth hβ.le
    _ = (β^2*(1+ε))*(l/β) := by field_simp

theorem power_comparison_root_iff (p : ℕ) (hp : 0 < p) (r x A : ℝ)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hPower : r^p = A) : A ≤ x^p ↔ r ≤ x := by
  rw [← hPower]
  exact pow_le_pow_iff_left₀ hr hx (Nat.ne_of_gt hp)

end NLAPositiveRootBisection

end
