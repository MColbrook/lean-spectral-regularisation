module

public import SpectralRegularisation.Implementation.AdjugateVectorCacheWork

@[expose] public section

namespace NLAAdjugateVectorWords
open NLAAdjugateVectorLayout NLAStridedRowCopyData

theorem row_before_right (k output row : ℕ) (hr : row<k) :
 rowSource k output row+2*k≤rightBase k output := by
 have hm : (row+1)*k≤k*k:=Nat.mul_le_mul_right k (by omega)
 have h:=adjugate_before_right k output
 unfold rowSource
 nlinarith

theorem column_word_before_left (k output i z : ℕ) (hi : i<k) (hz : z<2) :
 rightBase k output+2*i+z<leftBase k output := by
 unfold leftBase
 omega

theorem row_word_before_right (k output row j z : ℕ) (hr : row<k) (hj : j<k) (hz : z<2) :
 rowSource k output row+(2*j+z)<rightBase k output := by
 have h:=row_before_right k output row hr
 omega

theorem adjugate_word_before_right (k output i j z : ℕ) (hi : i<k) (hj : j<k) (hz : z<2) :
 output+2*(i*k+j)+z<rightBase k output := by
 have h:=adjugate_before_right k output
 have hq:=NLAAdjugateMaximumAlgebra.matrix_index_lt k ⟨i,hi⟩ ⟨j,hj⟩
 change i*k+j<k*k at hq
 nlinarith

theorem copied_column (k output col : ℕ) (initial memory : ℕ→ℝ)
 (hc : Copied initial memory k 1 (columnSource output col) (rightBase k output) k 1) :
 ∀ i<k,∀ z<2,memory (rightBase k output+2*i+z)=initial (output+2*(i*k+col)+z) := by
 intro i hi z hz
 have h:=hc i hi z hz
 simpa [columnSource,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
  Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem copied_row (k output row : ℕ) (initial memory : ℕ→ℝ)
 (hc : Copied initial memory k k (rowSource k output row) (leftBase k output) 1 k) :
 ∀ j<k,∀ z<2,memory (leftBase k output+2*j+z)=initial (output+2*(row*k+j)+z) := by
 intro j hj z hz
 have hz' : 2*j+z<2*k:=by omega
 have h:=hc 0 (by decide) (2*j+z) hz'
 simpa [rowSource,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
  Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

end NLAAdjugateVectorWords
