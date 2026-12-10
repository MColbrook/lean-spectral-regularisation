module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Pairwise Euclidean-gap specification. The loop scans ordinary node words;
no nearest-neighbour result or permutation is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGapMath
open NLAIndividualReferenceSelector

def scan (f : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => f (firstOther i)
  | k+1 => if k = i then scan f i k else min (scan f i k) (f k)

theorem scan_fold (f : ℕ → ℝ) (i n : ℕ) :
    scan f i n = (List.range n).foldl
      (fun best j => if j = i then best else min best (f j)) (f (firstOther i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scan,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,← ih]

theorem scan_le_seed (f : ℕ → ℝ) (i n : ℕ) :
    scan f i n ≤ f (firstOther i) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [scan]
    split_ifs
    · exact ih
    · exact (min_le_left _ _).trans ih

theorem scan_le (f : ℕ → ℝ) (i n j : ℕ) (hj : j < n) (hne : j ≠ i) :
    scan f i n ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      simp only [scan,if_neg hne]
      exact min_le_right _ _
    · have hold := ih (by omega)
      simp only [scan]
      split_ifs
      · exact hold
      · exact (min_le_left _ _).trans hold

theorem scan_attained (f : ℕ → ℝ) (i n : ℕ) :
    ∃ j, (j = firstOther i ∨ (j < n ∧ j ≠ i)) ∧ scan f i n = f j := by
  induction n with
  | zero => exact ⟨firstOther i,Or.inl rfl,rfl⟩
  | succ n ih =>
    obtain ⟨j,hj,hv⟩ := ih
    by_cases hi : n = i
    · refine ⟨j,?_,?_⟩
      · rcases hj with hj | hj
        · exact Or.inl hj
        · exact Or.inr ⟨by omega,hj.2⟩
      · simpa only [scan,if_pos hi] using hv
    · by_cases hmin : scan f i n ≤ f n
      · refine ⟨j,?_,?_⟩
        · rcases hj with hj | hj
          · exact Or.inl hj
          · exact Or.inr ⟨by omega,hj.2⟩
        · simpa only [scan,if_neg hi,min_eq_left hmin] using hv
      · exact ⟨n,Or.inr ⟨by omega,hi⟩,by
          simp only [scan,if_neg hi,min_eq_right (le_of_not_ge hmin)]⟩

theorem scan_nonnegative (f : ℕ → ℝ) (i n : ℕ) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ scan f i n := by
  obtain ⟨j,_,h⟩ := scan_attained f i n
  rw [h]
  exact hf j

theorem firstOther_valid (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    firstOther i < n ∧ firstOther i ≠ i := by
  simp only [firstOther]
  split_ifs <;> omega

theorem gapSq_eq_scan (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) :
    gapSq n memory nodes i = scan (distanceSq memory nodes i) i n := by
  rw [scan_fold]
  rfl

theorem gapSq_nonnegative (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) :
    0 ≤ gapSq n memory nodes i := by
  rw [gapSq_eq_scan]
  exact scan_nonnegative _ _ _ (fun j => Complex.normSq_nonneg _)

theorem gapSq_attained (n : ℕ) (hn : 2 ≤ n) (memory : ℕ → ℝ)
    (nodes i : ℕ) (hi : i < n) :
    0 ≤ gapSq n memory nodes i ∧
    (∃ j, j < n ∧ j ≠ i ∧ gapSq n memory nodes i = distanceSq memory nodes i j) ∧
    (∀ j, j < n → j ≠ i → gapSq n memory nodes i ≤ distanceSq memory nodes i j) := by
  refine ⟨gapSq_nonnegative n memory nodes i,?_,?_⟩
  · obtain ⟨j,hj,hv⟩ := scan_attained (distanceSq memory nodes i) i n
    rw [gapSq_eq_scan]
    rcases hj with hj | hj
    · subst j
      exact ⟨firstOther i,(firstOther_valid n i hn hi).1,
        (firstOther_valid n i hn hi).2,hv⟩
    · exact ⟨j,hj.1,hj.2,hv⟩
  · intro j hj hne
    rw [gapSq_eq_scan]
    exact scan_le _ _ _ _ hj hne

theorem gapSq_positive (n : ℕ) (hn : 2 ≤ n) (memory : ℕ → ℝ)
    (nodes i : ℕ) (hi : i < n)
    (hd : Function.Injective (fun j : Fin n =>
      NLAPolynomialDegree.readComplex memory nodes j)) :
    0 < gapSq n memory nodes i := by
  obtain ⟨_,⟨j,hj,hne,hg⟩,_⟩ := gapSq_attained n hn memory nodes i hi
  rw [hg]
  apply Complex.normSq_pos.mpr
  intro hz
  have he : NLAPolynomialDegree.readComplex memory nodes i =
      NLAPolynomialDegree.readComplex memory nodes j := sub_eq_zero.mp hz
  have hv := congrArg Fin.val (hd (show
      (fun j : Fin n => NLAPolynomialDegree.readComplex memory nodes j) ⟨i,hi⟩ =
      (fun j : Fin n => NLAPolynomialDegree.readComplex memory nodes j) ⟨j,hj⟩ from he))
  exact hne hv.symm

theorem distanceSq_eq_norm_sq (memory : ℕ → ℝ) (nodes i j : ℕ) :
    distanceSq memory nodes i j =
      ‖NLAPolynomialDegree.readComplex memory nodes i -
        NLAPolynomialDegree.readComplex memory nodes j‖ ^ 2 := by
  exact (Complex.sq_norm _).symm

end NLAIndividualReferenceSelectorGapMath
end
