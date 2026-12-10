module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBoundsWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowInvariant
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowBounds

structure Invariant (L : Layout) (initial : MachineState) (done : ℕ) (s : MachineState) : Prop where
  cached : Cached L done (done/L.outCols) (done%L.outCols) s
  completed : Completed L s.memory initial.memory done
  memoryFrame : ∀ z, z < L.output ∨ L.output+2*L.outCount*(L.outRows*L.outCols) ≤ z → s.memory z=initial.memory z
  indexFrame : ∀ i, 12800 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem ghost_next_indices (cols done : ℕ) (hCols : 0 < cols) (wrapped : Bool)
    (hWrapped : wrapped=true ↔ cols ≤ done%cols+1) :
    (done+1)/cols=(if wrapped then done/cols+1 else done/cols) ∧
      (done+1)%cols=(if wrapped then 0 else done%cols+1) := by
  have hRem : done%cols < cols := Nat.mod_lt done hCols
  have hDiv := Nat.mod_add_div done cols
  cases wrapped
  · have hNo : ¬cols ≤ done%cols+1 := by simpa only [Bool.false_eq_true,false_iff] using hWrapped
    have hNext : done%cols+1 < cols := by omega
    have hEq : done+1=cols*(done/cols)+(done%cols+1) := by omega
    rw [hEq,Nat.mul_add_div hCols,Nat.mul_add_mod,Nat.div_eq_of_lt hNext,Nat.mod_eq_of_lt hNext]
    simp
  · have hYes : cols ≤ done%cols+1 := by simpa only [Bool.true_eq,true_iff] using hWrapped
    have hEq : done+1=cols*(done/cols+1)+0 := by nlinarith
    rw [hEq,Nat.mul_add_div hCols,Nat.mul_add_mod]
    simp

theorem completed_next (L : Layout) (initial before memory : ℕ → ℝ) (done : ℕ)
    (hc : Completed L before initial done)
    (hCell : ∀ z < 2*L.outCount,
      memory (outputCursor L done+z)=expectedWord L initial (done/L.outCols) (done%L.outCols) z)
    (hFrame : ∀ z, z < outputCursor L done ∨ outputCursor L done+2*L.outCount ≤ z → memory z=before z) :
    Completed L memory initial (done+1) := by
  intro entry he offset ho
  by_cases hp : entry < done
  · have hm := Nat.mul_le_mul_left (2*L.outCount) (show entry+1 ≤ done by omega)
    have hz : outputCursor L entry+offset < outputCursor L done := by
      dsimp only [outputCursor]
      nlinarith
    exact (hFrame _ (Or.inl hz)).trans (hc entry hp offset ho)
  · have hd : entry=done := by omega
    subst entry
    exact hCell offset ho

theorem expectedWord_initial (L : Layout) (initial s : MachineState) (done row col offset : ℕ)
    (hInv : Invariant L initial done s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output) :
    expectedWord L s.memory row col offset=expectedWord L initial.memory row col offset := by
  unfold expectedWord
  split_ifs with h
  · have hp := source_prefix_before L 0 row col hBefore h.1 h.2.1
    have hsrc : sourceCursor L row col+2*available L row ≤ L.output := by simpa [outputCursor] using hp
    exact hInv.memoryFrame _ (Or.inl (by omega))
  · rfl

end NLABatchedPolynomialWindowInvariant
