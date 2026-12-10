module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowMemory
open NLABatchedPolynomialWindowData

theorem zero_cell (L : Layout) (initial memory : ℕ → ℝ) (done row col : ℕ)
    (hInvalid : ¬(L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols))
    (hz : ∀ offset < 2*L.outCount, memory (outputCursor L done+offset)=0) :
    ∀ offset < 2*L.outCount,
      memory (outputCursor L done+offset)=expectedWord L initial row col offset := by
  intro offset ho
  rw [hz offset ho]
  simp only [expectedWord]
  split_ifs with h
  · exact False.elim (hInvalid ⟨h.1,h.2.1⟩)
  · rfl

theorem copied_cell (L : Layout) (initial before zeroed memory : ℕ → ℝ)
    (done row col : ℕ)
    (hRow : L.rowStart+row < L.sourceRows) (hCol : L.colStart+col < L.sourceCols)
    (hz : ∀ offset < 2*L.outCount, zeroed (outputCursor L done+offset)=0)
    (hSource : ∀ z < 2*available L row,
      before (sourceCursor L row col+z)=initial (sourceCursor L row col+z))
    (hCopy : ∀ z < 2*available L row,
      memory (outputCursor L done+2*L.shift+z)=before (sourceCursor L row col+z))
    (hFrame : ∀ z, z < outputCursor L done+2*L.shift ∨
        outputCursor L done+2*L.shift+2*available L row ≤ z → memory z=zeroed z) :
    ∀ offset < 2*L.outCount,
      memory (outputCursor L done+offset)=expectedWord L initial row col offset := by
  intro offset ho
  by_cases hc : 2*L.shift ≤ offset ∧ offset < 2*L.shift+2*available L row
  · have hd : offset-2*L.shift < 2*available L row := by omega
    have he : outputCursor L done+2*L.shift+(offset-2*L.shift)=outputCursor L done+offset := by omega
    rw [←he,hCopy _ hd,hSource _ hd]
    simp only [expectedWord]
    rw [if_pos ⟨hRow,hCol,hc.1,hc.2⟩]
  · have hf : outputCursor L done+offset < outputCursor L done+2*L.shift ∨
        outputCursor L done+2*L.shift+2*available L row ≤ outputCursor L done+offset := by omega
    rw [hFrame _ hf,hz offset ho]
    simp only [expectedWord]
    rw [if_neg (by intro h; exact hc ⟨h.2.2.1,h.2.2.2⟩)]

end NLABatchedPolynomialWindowMemory
