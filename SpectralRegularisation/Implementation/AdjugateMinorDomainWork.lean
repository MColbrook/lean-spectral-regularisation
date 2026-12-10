module

public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork

@[expose] public section

namespace NLAAdjugateMinorDomain
open NLAAdjugateMinorAlgebra

theorem mapped_row_lt (k deletedRow row : ℕ) (hk : 0<k)
 (hd : deletedRow<k) (hr : row<k-1) : skipIndex deletedRow row<k := by
 have h:=skipIndex_lt (p:=k-1) (deleted:=deletedRow) (index:=row) (by omega) hr
 simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using h

theorem source_row_before_output (k source output deletedRow row : ℕ)
 (hk : 0<k) (hd : deletedRow<k) (hr : row<k-1)
 (hSep : source+2*k*k ≤ output) :
 source+2*(skipIndex deletedRow row*k)+2*k ≤ output+2*(row*(k-1)) := by
 have h:=mapped_row_lt k deletedRow row hk hd hr
 have hm:=Nat.mul_le_mul_right k (show skipIndex deletedRow row+1 ≤ k by omega)
 nlinarith

theorem output_row_before_end (k output row : ℕ) (hr : row<k-1) :
 output+2*(row*(k-1))+2*(k-1) ≤ output+2*((k-1)*(k-1)) := by
 have h:=Nat.mul_le_mul_right (k-1) (show row+1 ≤ k-1 by omega)
 nlinarith

theorem split_count (k deletedCol : ℕ) (hd : deletedCol<k) :
 2*deletedCol+2*(k-1-deletedCol)=2*(k-1) := by omega

theorem suffix_source_before_output (k sourceRow outputRow deletedCol : ℕ)
 (hd : deletedCol<k) (hs : sourceRow+2*k ≤ outputRow) :
 sourceRow+2*(deletedCol+1)+2*(k-1-deletedCol) ≤ outputRow := by omega

end NLAAdjugateMinorDomain
