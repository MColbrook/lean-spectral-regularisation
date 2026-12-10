module

public import SpectralRegularisation

@[expose] public section

/-! Proof-producing binary upper-square approximation on the normalized domain.
No square-root primitive is used: the recurrence compares a midpoint square.
The executed ordinary program is a separate refinement obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPositiveSquareBisection

def midpoint (lo hi : ℝ) : ℝ := (lo+hi)/2
def bisect (q lo hi : ℝ) : ℝ×ℝ :=
  if (midpoint lo hi)^2<q then (midpoint lo hi,hi) else (lo,midpoint lo hi)
def bounds (q : ℝ) : ℕ→ℝ×ℝ
  | 0 => (0,2)
  | b+1 => bisect q (bounds q b).1 (bounds q b).2

theorem bisect_preserves (q lo hi : ℝ) (hlo : 0≤lo) (horder : lo≤hi)
    (hLower : lo^2≤q) (hUpper : q≤hi^2) :
    0≤(bisect q lo hi).1 ∧ (bisect q lo hi).1≤(bisect q lo hi).2 ∧
      (bisect q lo hi).1^2≤q ∧ q≤(bisect q lo hi).2^2 := by
  unfold bisect
  split_ifs with h
  · dsimp
    exact ⟨by dsimp [midpoint]; linarith,by dsimp [midpoint]; linarith,
      le_of_lt h,hUpper⟩
  · dsimp
    exact ⟨hlo,by dsimp [midpoint]; linarith,hLower,le_of_not_gt h⟩

theorem bisect_width (q lo hi : ℝ) :
    (bisect q lo hi).2-(bisect q lo hi).1=(hi-lo)/2 := by
  unfold bisect
  split_ifs <;> dsimp <;> unfold midpoint <;> ring

theorem bounds_valid (q : ℝ) (hOne : 1≤q) (hFour : q≤4) (b : ℕ) :
    0≤(bounds q b).1 ∧ (bounds q b).1≤(bounds q b).2 ∧
      (bounds q b).1^2≤q ∧ q≤(bounds q b).2^2 := by
  induction b with
  | zero => norm_num [bounds]; constructor <;> linarith
  | succ b ih =>
    exact bisect_preserves q _ _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

theorem bounds_width (q : ℝ) (b : ℕ) :
    (bounds q b).2-(bounds q b).1=2*(1/2:ℝ)^b := by
  induction b with
  | zero => norm_num [bounds]
  | succ b ih =>
    change (bisect q (bounds q b).1 (bounds q b).2).2-
      (bisect q (bounds q b).1 (bounds q b).2).1=_
    rw [bisect_width,ih,pow_succ]
    ring

theorem bounds_upper_ge_one (q : ℝ) (hOne : 1≤q) (hFour : q≤4) (b : ℕ) :
    1≤(bounds q b).2 := by
  rcases bounds_valid q hOne hFour b with ⟨hlo,horder,hLower,hUpper⟩
  nlinarith

theorem upper_relative_square (q lo hi width : ℝ) (hOne : 1≤q)
    (hlo : 0≤lo) (hLower : lo^2≤q) (hwidth : hi-lo=width)
    (hw : 0≤width) :
    hi^2≤(1+width)^2*q := by
  have hlq : lo≤q := by
    by_cases h : lo≤1
    · exact le_trans h hOne
    · have hm : 0≤lo*(lo-1) := mul_nonneg hlo (by linarith)
      nlinarith
  have hhi : hi=lo+width := by linarith
  rw [hhi]
  have hA : 0≤(q-1)*width^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hB : 0≤(q-lo)*width := mul_nonneg (by linarith) hw
  nlinarith

theorem bounds_relative_square (q : ℝ) (hOne : 1≤q) (hFour : q≤4) (b : ℕ) :
    (bounds q b).2^2≤(1+2*(1/2:ℝ)^b)^2*q := by
  rcases bounds_valid q hOne hFour b with ⟨hlo,horder,hLower,hUpper⟩
  exact upper_relative_square q _ _ _ hOne hlo hLower (bounds_width q b) (by positivity)

theorem scaled_bounds (q c : ℝ) (hOne : 1≤q) (hFour : q≤4)
    (hc : 0<c) (b : ℕ) :
    0<c*(bounds q b).2 ∧ c^2*q≤(c*(bounds q b).2)^2 ∧
      (c*(bounds q b).2)^2≤(1+2*(1/2:ℝ)^b)^2*(c^2*q) := by
  have hValid := bounds_valid q hOne hFour b
  refine ⟨mul_pos hc (lt_of_lt_of_le (by norm_num) (bounds_upper_ge_one q hOne hFour b)),?_,?_⟩
  · calc
      c^2*q≤c^2*(bounds q b).2^2 :=
        mul_le_mul_of_nonneg_left hValid.2.2.2 (sq_nonneg _)
      _ = (c*(bounds q b).2)^2 := by ring
  · calc
      (c*(bounds q b).2)^2=c^2*(bounds q b).2^2 := by ring
      _ ≤ c^2*((1+2*(1/2:ℝ)^b)^2*q) :=
        mul_le_mul_of_nonneg_left (bounds_relative_square q hOne hFour b) (sq_nonneg _)
      _ = (1+2*(1/2:ℝ)^b)^2*(c^2*q) := by ring

end NLARootPositiveSquareBisection
end
