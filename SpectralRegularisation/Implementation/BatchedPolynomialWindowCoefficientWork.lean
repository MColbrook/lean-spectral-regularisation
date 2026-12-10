module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowExecutionWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowCoefficient
open NLABatchedPolynomialWindowData

def expectedCoefficient (L : Layout) (initial : ℕ → ℝ) (row col j : ℕ) : ℂ :=
  if L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
      L.shift ≤ j ∧ j < L.shift+available L row then
    ⟨initial (sourceCursor L row col+2*(j-L.shift)),
      initial (sourceCursor L row col+2*(j-L.shift)+1)⟩
  else 0

theorem expected_complex (L : Layout) (initial : ℕ → ℝ) (row col j : ℕ) :
    (⟨expectedWord L initial row col (2*j),expectedWord L initial row col (2*j+1)⟩ : ℂ)=
      expectedCoefficient L initial row col j := by
  unfold expectedCoefficient
  by_cases h : L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
      L.shift ≤ j ∧ j < L.shift+available L row
  · rw [if_pos h]
    have hEven : L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
        2*L.shift ≤ 2*j ∧ 2*j < 2*L.shift+2*available L row := by
      refine ⟨h.1,h.2.1,?_,?_⟩ <;> omega
    have hOdd : L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
        2*L.shift ≤ 2*j+1 ∧ 2*j+1 < 2*L.shift+2*available L row := by
      refine ⟨h.1,h.2.1,?_,?_⟩ <;> omega
    have he : 2*j-2*L.shift=2*(j-L.shift) := by omega
    have ho : 2*j+1-2*L.shift=2*(j-L.shift)+1 := by omega
    simp only [expectedWord]
    rw [if_pos hEven,if_pos hOdd,he,ho]
    simp only [Nat.add_assoc]
  · rw [if_neg h]
    have hEven : ¬(L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
        2*L.shift ≤ 2*j ∧ 2*j < 2*L.shift+2*available L row) := by
      intro hh
      apply h
      exact ⟨hh.1,hh.2.1,by omega,by omega⟩
    have hOdd : ¬(L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
        2*L.shift ≤ 2*j+1 ∧ 2*j+1 < 2*L.shift+2*available L row) := by
      intro hh
      apply h
      exact ⟨hh.1,hh.2.1,by omega,by omega⟩
    simp only [expectedWord]
    rw [if_neg hEven,if_neg hOdd]
    rfl

theorem completed_coefficient (L : Layout) (memory initial : ℕ → ℝ) (entries entry j : ℕ)
    (hc : Completed L memory initial entries) (he : entry < entries) (hj : j < L.outCount) :
    (⟨memory (outputCursor L entry+2*j),memory (outputCursor L entry+(2*j+1))⟩ : ℂ)=
      expectedCoefficient L initial (entry/L.outCols) (entry%L.outCols) j := by
  rw [hc entry he (2*j) (by omega),hc entry he (2*j+1) (by omega)]
  exact expected_complex L initial _ _ j

end NLABatchedPolynomialWindowCoefficient
