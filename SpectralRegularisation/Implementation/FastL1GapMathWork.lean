module

public import SpectralRegularisation.Implementation.FastL1DefinitionsWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGapMathWork

@[expose] public section

/-! Reuse of the previously checked bounded fold-min/attainment lemmas.
No repeated scan-induction proof credit; all distinct original labels,
including nodes with equal coordinates, remain in the minimum. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Nearest
open NLAPolynomialDegree NLAIndividualReferenceSelectorGapMath

theorem distance_nonnegative (memory : ℕ → ℝ) (nodes i j : ℕ) : 0 ≤ distance memory nodes i j :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem gap_eq_scan (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) :
    gap n memory nodes i=scan (distance memory nodes i) i n := by
  rw [scan_fold]
  rfl

theorem gap_nonnegative (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) : 0 ≤ gap n memory nodes i := by
  rw [gap_eq_scan]
  exact scan_nonnegative _ _ _ (fun j=>distance_nonnegative memory nodes i j)

theorem gap_attained (n : ℕ) (hn : 2 ≤ n) (memory : ℕ → ℝ)
    (nodes i : ℕ) (hi : i<n) :
    0 ≤ gap n memory nodes i ∧
      (∃ j,j<n ∧ j≠i ∧ gap n memory nodes i=distance memory nodes i j) ∧
      (∀ j,j<n → j≠i → gap n memory nodes i ≤ distance memory nodes i j) := by
  refine ⟨gap_nonnegative n memory nodes i,?_,?_⟩
  · obtain ⟨j,hj,hv⟩:=scan_attained (distance memory nodes i) i n
    rw [gap_eq_scan]
    rcases hj with hj|hj
    · subst j
      exact ⟨NLAIndividualReferenceSelector.firstOther i,(firstOther_valid n i hn hi).1,
        (firstOther_valid n i hn hi).2,hv⟩
    · exact ⟨j,hj.1,hj.2,hv⟩
  · intro j hj hne
    rw [gap_eq_scan]
    exact scan_le _ _ _ _ hj hne

end NLAFastL1Nearest
end
