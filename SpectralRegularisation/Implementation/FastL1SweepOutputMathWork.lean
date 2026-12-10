module

public import SpectralRegularisation.Implementation.FastL1SweepPrefixMathWork
public import SpectralRegularisation.Implementation.FastL1MinimumAccumulatorCorrectWork

@[expose] public section

/-! Output invariant for a sweep in original-label order. Each processed
word is the exact minimum of its entry value and the queried candidate
set, expressed by attainment and upper bounds. Empty sets need no
sentinel. These are mathematical consequences of actual scalar stores. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepOutputMath
open NLAFastL1SweepPrefixMath

def Result (f baseline : ℕ → ℝ) (candidates : ℕ → Finset ℕ) (q : ℕ) (value : ℝ) : Prop:=
  (value=baseline q ∨ ∃ j∈candidates q,value=f j-f q) ∧ value ≤ baseline q ∧
    ∀ j∈candidates q,value ≤ f j-f q

def Processed (n i base : ℕ) (labels : ℕ → ℕ) (f baseline : ℕ → ℝ)
    (candidates : ℕ → Finset ℕ) (memory : ℕ → ℝ) : Prop:=
  ∀ q,q<n → (q∈inserted labels i → Result f baseline candidates q (memory (base+q))) ∧
    (q∉inserted labels i → memory (base+q)=baseline q)

theorem empty_result (f baseline : ℕ → ℝ) (candidates : ℕ → Finset ℕ) (q : ℕ)
    (hEmpty : candidates q=∅) : Result f baseline candidates q (baseline q) := by
  refine ⟨Or.inl rfl,le_rfl,?_⟩
  intro j hj
  exact False.elim (by simpa only [hEmpty,Finset.notMem_empty] using hj)

theorem minimum_result (f baseline : ℕ → ℝ) (candidates : ℕ → Finset ℕ) (q j : ℕ)
    (hj : j∈candidates q) (hMin : ∀ k∈candidates q,f j ≤ f k) :
    Result f baseline candidates q (min (baseline q) (f j-f q)) := by
  refine ⟨?_,min_le_left _ _,?_⟩
  · by_cases h : baseline q ≤ f j-f q
    · exact Or.inl (min_eq_left h)
    · exact Or.inr ⟨j,hj,min_eq_right (le_of_not_ge h)⟩
  · intro k hk
    exact (min_le_right _ _).trans (sub_le_sub_right (hMin k hk) _)

theorem current_fresh (labels : ℕ → ℕ) (n i : ℕ) (hi : i<n)
    (hInj : ∀ a,a<n → ∀ b,b<n → labels a=labels b → a=b) : labels i∉inserted labels i := by
  intro hMem
  obtain ⟨j,hj,hEq⟩:=Finset.mem_image.mp hMem
  have hJ : j < i:=Finset.mem_range.mp hj
  have hEqual:=hInj j (by omega) i hi hEq
  omega

theorem processed_zero (n base : ℕ) (labels : ℕ → ℕ) (f baseline : ℕ → ℝ)
    (candidates : ℕ → Finset ℕ) (memory : ℕ → ℝ)
    (hInitial : ∀ q,q<n → memory (base+q)=baseline q) :
    Processed n 0 base labels f baseline candidates memory := by
  intro q hq
  constructor
  · intro hMem
    exact False.elim (by simpa only [inserted_zero,Finset.notMem_empty] using hMem)
  · intro _
    exact hInitial q hq

theorem processed_step (n i base : ℕ) (labels : ℕ → ℕ) (f baseline : ℕ → ℝ)
    (candidates : ℕ → Finset ℕ) (old new : ℕ → ℝ) (value : ℝ)
    (hOld : Processed n i base labels f baseline candidates old)
    (hCurrent : Result f baseline candidates (labels i) value)
    (hValue : new (base+labels i)=value)
    (hOther : ∀ q,q<n → q≠labels i → new (base+q)=old (base+q)) :
    Processed n (i+1) base labels f baseline candidates new := by
  intro q hq
  obtain ⟨hDone,hPending⟩:=hOld q hq
  by_cases hEq : q=labels i
  · subst q
    constructor
    · intro _
      rw [hValue]
      exact hCurrent
    · intro hNot
      exact False.elim (hNot (by rw [inserted_succ];exact Finset.mem_insert_self _ _))
  · constructor
    · intro hMem
      have hOldMem : q∈inserted labels i:=by
        rw [inserted_succ] at hMem
        rcases Finset.mem_insert.mp hMem with h|h
        · exact False.elim (hEq h)
        · exact h
      rw [hOther q hq hEq]
      exact hDone hOldMem
    · intro hNot
      have hOldNot : q∉inserted labels i:=by
        intro hMem
        exact hNot (by rw [inserted_succ];exact Finset.mem_insert_of_mem hMem)
      exact (hOther q hq hEq).trans (hPending hOldNot)

theorem processed_final (n base : ℕ) (labels : ℕ → ℕ) (f baseline : ℕ → ℝ)
    (candidates : ℕ → Finset ℕ) (memory : ℕ → ℝ)
    (hOriginal : ∀ q,q<n → ∃ g,g<n ∧ labels g=q)
    (hDone : Processed n n base labels f baseline candidates memory) :
    ∀ q,q<n → Result f baseline candidates q (memory (base+q)) := by
  intro q hq
  obtain ⟨g,hg,hLabel⟩:=hOriginal q hq
  exact (hDone q hq).1 (Finset.mem_image.mpr ⟨g,Finset.mem_range.mpr hg,hLabel⟩)

end NLAFastL1SweepOutputMath
end
