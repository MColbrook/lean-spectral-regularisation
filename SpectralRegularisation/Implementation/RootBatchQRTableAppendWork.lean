module

public import SpectralRegularisation.Implementation.RootBatchResidentSignedTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

/-- Appending a column leaves the old packed columns unchanged. Each
signed bias acquires its new coefficient contribution. -/
theorem matrix_append_bias (bits rows j : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (i : ℕ) :
    (preparePackedMatrix bits rows (j+1) H M).rowBias i=(preparePackedMatrix bits rows j H M).rowBias i+
      (H:ℝ)*((M i j:ℝ)+(H:ℝ)):=by
  simp [preparePackedMatrix,Finset.sum_range_succ];ring

theorem matrix_append_columns (bits rows j : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (i : ℕ) :
    (preparePackedMatrix bits rows (j+1) H M).columns i=(preparePackedMatrix bits rows j H M).columns i:=rfl

/-- Appending a row adds one signed digit at the current radix power to
each packed column. Previous row biases and the prior digits survive. -/
theorem matrix_append_row_digit (bits rows cols : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (j : ℕ) :
    (preparePackedMatrix bits (rows+1) cols H M).columns j=(preparePackedMatrix bits rows cols H M).columns j+
      ((M rows j:ℝ)+(H:ℝ))*((2^bits:ℕ):ℝ)^rows :=by simp [preparePackedMatrix,Finset.sum_range_succ]

theorem matrix_append_row_bias (bits rows cols : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (i : ℕ) :
    (preparePackedMatrix bits (rows+1) cols H M).rowBias i=(preparePackedMatrix bits rows cols H M).rowBias i:=rfl

theorem row_bias_as_sum (bits rows cols : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (i : ℕ) :
    (preparePackedMatrix bits rows cols H M).rowBias i=∑ k∈Finset.range cols,(H:ℝ)*((M i k:ℝ)+(H:ℝ)):=by
  unfold preparePackedMatrix;simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum];ring
end NLARootBatch.Packed
end
