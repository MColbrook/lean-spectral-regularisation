module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsDataWork

@[expose] public section

/-! Attributed finite paired-word prefix/translation identities. Exact
sum-of-squares and ordinary bilinear products receive no native trust. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsWordFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationCandidateStatistics
open scoped BigOperators

theorem complex_prefix (old new : ℕ → ℝ) (frontier base i : ℕ)
    (hm : ∀ a : ℕ,a < frontier → new a=old a) (hEnd : base+2*i+2 ≤ frontier) :
    readComplex new base i=readComplex old base i := by
  apply Complex.ext
  · exact hm _ (by omega)
  · exact hm _ (by omega)

theorem complex_slot (memory : ℕ → ℝ) (base j : ℕ) :
    readComplex memory (base+2*j) 0=readComplex memory base j := by simp [readComplex]

theorem complex_row (memory : ℕ → ℝ) (base n j k : ℕ) :
    readComplex memory (base+2*n*j) k=readComplex memory base (n*j+k) := by
  simp [readComplex,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem value_prefix (old new : ℕ → ℝ) (frontier source n : ℕ)
    (hm : ∀ a : ℕ,a < frontier → new a=old a) (hEnd : source+2*n ≤ frontier) :
    NLAVectorSquaredSumProgram.value n 1 source new=NLAVectorSquaredSumProgram.value n 1 source old := by
  unfold NLAVectorSquaredSumProgram.value
  apply Finset.sum_congr rfl
  intro k hk
  have hk:=Finset.mem_range.mp hk
  rw [hm _ (by omega),hm _ (by omega)]

theorem value_complex (n source : ℕ) (memory : ℕ → ℝ) :
    NLAVectorSquaredSumProgram.value n 1 source memory=
      ∑ k : Fin n,Complex.normSq (readComplex memory source k.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>Complex.normSq (readComplex memory source k))]
  simp [NLAVectorSquaredSumProgram.value,Complex.normSq_apply,readComplex,pow_two]

theorem product_row_value (n Xt Y j : ℕ) (memory : ℕ → ℝ) :
    NLAGeneralRectangularProductWords.entryValue memory 1 n (Y+2*n*j) (Xt+2*n*j) 0 0=
      ∑ k∈Finset.range n,readComplex memory Y (n*j+k)*readComplex memory Xt (n*j+k) := by
  simp only [NLAGeneralRectangularProductWords.entryValue,Nat.zero_mul,Nat.zero_add,
    Nat.mul_one,Nat.add_zero,complex_row]

theorem square_nonnegative (z : ℂ) : (0:ℝ) ≤ Complex.normSq z := by
  simp only [Complex.normSq_apply]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem columnSquare_nonnegative (initial : MachineState) (i : Fin (initial.indices 0)) :
    0 ≤ columnSquare initial i := Finset.sum_nonneg (fun _ _=>square_nonnegative _)

theorem rowSquare_nonnegative (initial : MachineState) (i : Fin (initial.indices 0)) :
    0 ≤ rowSquare initial i := Finset.sum_nonneg (fun _ _=>square_nonnegative _)

end NLALocalIterationCandidateStatisticsWordFrames
end
