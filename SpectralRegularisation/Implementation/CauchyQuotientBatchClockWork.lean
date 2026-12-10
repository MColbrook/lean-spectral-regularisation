module

public import SpectralRegularisation.Implementation.CauchyQuotientBatchProgramWork

@[expose] public section
namespace NLACauchyQuotientBatchClock
/- This is the proposed fully charged loop budget; execution is proved in the separate whole client, not assumed here. -/
def batchClock (rows n : ℕ) : ℕ:=rows*(31*n+20)+20
theorem batchClock_le_linear (rows n : ℕ) : batchClock rows n ≤ 70*(rows+1)*(n+1) := by
  unfold batchClock
  nlinarith
end NLACauchyQuotientBatchClock
