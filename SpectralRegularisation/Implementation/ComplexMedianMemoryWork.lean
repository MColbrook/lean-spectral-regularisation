module

public import SpectralRegularisation.Implementation.RealMergeMemoryWork
public import SpectralRegularisation.Implementation.CoordinateMedianWork

@[expose] public section

/-! Stored-word separation and the mathematical middle element used by the
executed median client. The reused mathematical median is the frozen
MedianFilter25 definition; its14 proofs/2 definitions carry zero new credit.
These lemmas do not assume or manufacture any runtime sorting trace. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexMedianMemory
open NLARealMergeMemory

theorem reads_imag_after_real_sort (memory next : ℕ → ℝ) (arena : ℕ) (xs : List ℂ)
    (hRead : Reads memory (arena+2*xs.length) (xs.map Complex.im))
    (hFrame : ∀ a, (a < arena ∨ arena+xs.length ≤ a) →
      (a < arena+xs.length ∨ arena+xs.length+xs.length ≤ a) → next a=memory a) :
    Reads next (arena+2*xs.length) (xs.map Complex.im) := by
  intro j hj
  rw [hFrame _ (Or.inr (by omega)) (Or.inr (by omega))]
  exact hRead j hj

theorem reads_real_after_imag_sort (memory next : ℕ → ℝ) (arena pointer : ℕ) (xs : List ℂ)
    (hPointer : pointer=arena ∨ pointer=arena+xs.length)
    (hRead : Reads memory pointer ((xs.map Complex.re).mergeSort (fun u v => decide (u ≤ v))))
    (hFrame : ∀ a, (a < arena+2*xs.length ∨ arena+2*xs.length+xs.length ≤ a) →
      (a < arena+3*xs.length ∨ arena+3*xs.length+xs.length ≤ a) → next a=memory a) :
    Reads next pointer ((xs.map Complex.re).mergeSort (fun u v => decide (u ≤ v))) := by
  intro j hj
  have hjN : j < xs.length := by simpa only [List.length_mergeSort,List.length_map] using hj
  have hSmall : pointer+j < arena+2*xs.length := by rcases hPointer with h|h <;> omega
  rw [hFrame _ (Or.inl hSmall) (Or.inl (by omega))]
  exact hRead j hj

theorem outside_four_arrays (memory projected realSorted imagSorted : ℕ → ℝ)
    (arena n : ℕ)
    (hProject : ∀ a, (a < arena ∨ arena+n ≤ a) →
      (a < arena+2*n ∨ arena+2*n+n ≤ a) → projected a=memory a)
    (hReal : ∀ a, (a < arena ∨ arena+n ≤ a) →
      (a < arena+n ∨ arena+n+n ≤ a) → realSorted a=projected a)
    (hImag : ∀ a, (a < arena+2*n ∨ arena+2*n+n ≤ a) →
      (a < arena+3*n ∨ arena+3*n+n ≤ a) → imagSorted a=realSorted a) :
    ∀ a, (a < arena ∨ arena+4*n ≤ a) → imagSorted a=memory a := by
  intro a ha
  rw [hImag a (by omega) (by omega),hReal a (by omega) (by omega),hProject a (by omega) (by omega)]

theorem getD_eq_getElem (xs : List ℝ) (j : ℕ) (hj : j < xs.length) : xs.getD j 0=xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j => simpa using ih j (by simpa using hj)

theorem median_eq_getD (xs : List ℝ) (h : 0 < xs.length) :
    NLACoordinateMedian.median xs=
      (xs.mergeSort (fun u v => decide (u ≤ v))).getD (xs.length/2) 0 := by
  rw [NLACoordinateMedian.median_eq_sorted_get xs h]
  symm
  exact getD_eq_getElem _ _ (by rw [List.length_mergeSort];omega)

end NLAComplexMedianMemory
end
