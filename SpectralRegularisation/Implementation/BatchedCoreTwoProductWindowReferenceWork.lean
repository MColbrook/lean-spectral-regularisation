module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowExecutionWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreTwoProductWindowReference
open NLABatchedPolynomialWindowData

def sourceReadEnd (V : Layout) : ℕ :=
  V.source+2*(V.sourceRows*V.rowStride+V.sourceCols*V.colStride+V.sourceCount)

theorem expected_prefix (V : Layout) (B : ℕ) (initial memory : ℕ → ℝ)
    (hBefore : sourceReadEnd V ≤ B) (hPrefix : ∀ z, z<B → memory z=initial z)
    (row col offset : ℕ) : expectedWord V memory row col offset=expectedWord V initial row col offset := by
  unfold expectedWord
  by_cases h : V.rowStart+row<V.sourceRows ∧ V.colStart+col<V.sourceCols ∧
      2*V.shift ≤ offset ∧ offset<2*V.shift+2*available V row
  · rw [if_pos h,if_pos h]
    have hr:=Nat.mul_le_mul_right V.rowStride (Nat.le_of_lt h.1)
    have hc:=Nat.mul_le_mul_right V.colStride (Nat.le_of_lt h.2.1)
    have ha : available V row ≤ V.sourceCount := Nat.min_le_left _ _
    have hs : sourceCursor V row col+2*available V row ≤ B := by
      dsimp only [sourceReadEnd] at hBefore
      dsimp only [sourceCursor,rowBase]
      nlinarith only [hBefore,hr,hc,ha]
    apply hPrefix
    have ho : offset-2*V.shift<2*available V row := by omega
    omega
  · rw [if_neg h,if_neg h]

theorem completed_initial_prefix (V : Layout) (B done : ℕ) (original initial memory : ℕ → ℝ)
    (hCompleted : Completed V memory initial done)
    (hBefore : sourceReadEnd V ≤ B) (hPrefix : ∀ z, z<B → initial z=original z) :
    Completed V memory original done := by
  intro entry he offset ho
  rw [hCompleted entry he offset ho,expected_prefix V B original initial hBefore hPrefix]

theorem completed_output_frame (V : Layout) (done : ℕ) (initial memory final : ℕ → ℝ)
    (hCompleted : Completed V memory initial done)
    (hFrame : ∀ z, V.output ≤ z → z<V.output+2*V.outCount*done → final z=memory z) :
    Completed V final initial done := by
  intro entry he offset ho
  have hMul:=Nat.mul_le_mul_right (2*V.outCount) (show entry+1 ≤ done by omega)
  have hLower : V.output ≤ outputCursor V entry+offset := by dsimp [outputCursor];omega
  have hUpper : outputCursor V entry+offset<V.output+2*V.outCount*done := by
    dsimp only [outputCursor]
    nlinarith only [hMul,ho]
  rw [hFrame _ hLower hUpper]
  exact hCompleted entry he offset ho

end NLABatchedCoreTwoProductWindowReference
