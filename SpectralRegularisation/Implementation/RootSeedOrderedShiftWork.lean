module

public import SpectralRegularisation

@[expose] public section

/-! Ordered real shifts used for the seed's distinct assigned nodes and its
later separated triangular diagonal. All bounds are exact inequalities;
there is no floating-point comparison or numerical oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOrderedShift

def shiftedNodes {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (i : Fin n) : ℂ :=
  nodes i+Complex.ofReal ((i.val:ℝ)*step)

theorem real_gap {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 ≤ step)
    (horder : Monotone (fun i=>(nodes i).re)) (i j : Fin n) (hij : i < j) :
    step ≤ (shiftedNodes nodes step j).re-(shiftedNodes nodes step i).re := by
  have ho:=horder (le_of_lt hij)
  have hindex : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
    exact_mod_cast (show i.val+1 ≤ j.val by omega)
  have hm:=mul_le_mul_of_nonneg_right hindex hs
  simp only [shiftedNodes,Complex.add_re,Complex.ofReal_re]
  nlinarith

theorem real_strictMono {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 < step)
    (horder : Monotone (fun i=>(nodes i).re)) :
    StrictMono (fun i=>(shiftedNodes nodes step i).re) := by
  intro i j hij
  have hg:=real_gap nodes step hs.le horder i j hij
  linarith

theorem shiftedNodes_injective {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 < step)
    (horder : Monotone (fun i=>(nodes i).re)) :
    Function.Injective (shiftedNodes nodes step) := by
  intro i j he
  exact (real_strictMono nodes step hs horder).injective (congrArg Complex.re he)

theorem norm_shifted_sub {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 ≤ step)
    (i : Fin n) : ‖shiftedNodes nodes step i-nodes i‖=(i.val:ℝ)*step := by
  simp [shiftedNodes,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)]

theorem norm_shifted_sub_le {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 ≤ step)
    (i : Fin n) : ‖shiftedNodes nodes step i-nodes i‖ ≤ (n:ℝ)*step := by
  rw [norm_shifted_sub nodes step hs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt i.isLt)) hs

theorem pairwise_norm_gap {n : ℕ} (nodes : Fin n→ℂ) (step : ℝ) (hs : 0 ≤ step)
    (horder : Monotone (fun i=>(nodes i).re)) (i j : Fin n) (hne : i≠j) :
    step ≤ ‖shiftedNodes nodes step i-shiftedNodes nodes step j‖ := by
  rcases lt_or_gt_of_ne hne with hij|hij
  · have hg:=real_gap nodes step hs horder i j hij
    have hr:=(le_abs_self ((shiftedNodes nodes step j-shiftedNodes nodes step i).re)).trans
      (Complex.abs_re_le_norm _)
    rw [norm_sub_rev]
    simp only [Complex.sub_re] at hr
    linarith
  · have hg:=real_gap nodes step hs horder j i hij
    have hr:=(le_abs_self ((shiftedNodes nodes step i-shiftedNodes nodes step j).re)).trans
      (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re] at hr
    linarith

end NLARootSeedOrderedShift
end
