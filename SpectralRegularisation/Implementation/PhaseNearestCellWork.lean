module

public import SpectralRegularisation

@[expose] public section

/-! Integer-cell geometry for the actual bounded comparison primitive. These
lemmas do not choose a runtime index or assume a future successful trial. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseNearestCell

theorem nearest_of_half_cell (x : ℝ) (q : ℕ)
    (hlo : (q:ℝ)≤x+1/2) (hhi : x+1/2<(q:ℝ)+1) :
    ∀ j : ℕ, |x-(q:ℝ)|≤|x-(j:ℝ)| := by
  intro j
  have hsquare : (x-(q:ℝ))^2≤(x-(j:ℝ))^2 := by
    rcases lt_trichotomy j q with hj|rfl|hj
    · have hJ : (j:ℝ)+1≤(q:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hp : 0≤((q:ℝ)-(j:ℝ))*(2*x-(q:ℝ)-(j:ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hp]
    · rfl
    · have hJ : (q:ℝ)+1≤(j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hp : 0≤((j:ℝ)-(q:ℝ))*((j:ℝ)+(q:ℝ)-2*x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hp]
  nlinarith [sq_abs (x-(q:ℝ)),sq_abs (x-(j:ℝ)),abs_nonneg (x-(q:ℝ)),abs_nonneg (x-(j:ℝ))]

theorem zero_nearest (x : ℝ) (hx : x≤0) :
    ∀ j : ℕ, |x-(0:ℝ)|≤|x-(j:ℝ)| := by
  intro j
  have hj : (0:ℝ)≤j := Nat.cast_nonneg j
  rw [sub_zero,abs_of_nonpos hx,abs_of_nonpos (by linarith : x-(j:ℝ)≤0)]
  linarith

theorem upper_nearest (M : ℕ) (x : ℝ) (hx : (M:ℝ)≤x) :
    ∀ j : ℕ, j≤M → |x-(M:ℝ)|≤|x-(j:ℝ)| := by
  intro j hj
  have hJ : (j:ℝ)≤M := by exact_mod_cast hj
  rw [abs_of_nonneg (by linarith : 0≤x-(M:ℝ)),
    abs_of_nonneg (by linarith : 0≤x-(j:ℝ))]
  linarith

theorem unique_of_distance_lt_half (x : ℝ) (q j : ℕ)
    (hNearest : |x-(q:ℝ)|≤|x-(j:ℝ)|) (hClose : |x-(j:ℝ)|<1/2) : q=j := by
  by_contra hne
  have hApart : (1:ℝ)≤|(q:ℝ)-(j:ℝ)| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hc : (q:ℝ)+1≤j := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith : (q:ℝ)-(j:ℝ)≤0)]
      linarith
    · have hc : (j:ℝ)+1≤q := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith : 0≤(q:ℝ)-(j:ℝ))]
      linarith
  have ht : |(q:ℝ)-(j:ℝ)|≤|x-(q:ℝ)|+|x-(j:ℝ)| := by
    have h:=abs_sub_le (q:ℝ) x (j:ℝ)
    simpa only [abs_sub_comm (q:ℝ) x] using h
  linarith

end NLAPhaseNearestCell
