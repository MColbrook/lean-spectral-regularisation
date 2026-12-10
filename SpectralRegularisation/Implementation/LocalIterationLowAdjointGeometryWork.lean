module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointDataWork

@[expose] public section

/-! Exact rectangular gather addresses and honest linear work bound.
No square padding, source magnitude or positivity premise is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointGeometry
open NLAPolynomialDegree NLALocalIterationLowAdjointProgram

theorem gather_separate (rows cols S T i : ℕ) (hi : i < cols)
    (hs : S+2*(rows*cols)+2*cols <= T) :
    S+2*i+rows*(2*cols) <= T := by nlinarith only [hi,hs]

theorem row_end (rows cols D i : ℕ) (hi : i < cols) :
    D+2*(i*rows)+2*rows <= D+2*(rows*cols) := by
  have h:=Nat.mul_le_mul_left (2*rows) (Nat.succ_le_of_lt hi)
  nlinarith only [h]

theorem source_entry_end (rows cols S i j : ℕ) (hi : i < cols) (hj : j < rows) :
    S+2*(j*cols+i)+2 <= S+2*(rows*cols) := by
  have h:=Nat.mul_le_mul_left cols (Nat.succ_le_of_lt hj)
  nlinarith only [h,hi]

theorem copied_word (rows cols S T i : ℕ) (old new : ℕ → ℝ)
    (h : NLAStridedRowCopyData.Copied old new cols 1 (S+2*i) T rows 1) (j : Fin rows) :
    readComplex new T j.val=readComplex old S (j.val*cols+i) := by
  apply Complex.ext
  · have w:=h j.val j.isLt 0 (by decide)
    simpa [readComplex,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using w
  · have w:=h j.val j.isLt 1 (by decide)
    simpa [readComplex,Nat.mul_add,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using w

theorem clock_linear (rows cols : ℕ) : clock rows cols <= 200*(rows+1)*(cols+1) := by
  unfold clock bodyBound
  nlinarith [Nat.zero_le (rows*cols)]

end NLALocalIterationLowAdjointGeometry
end
