module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantContractDraftWork

@[expose] public section

/-! The bound `controlBudget` sums the lengths of the basic blocks in the pivot controller.
-/
namespace NLAExactPivotDeterminantDraft

def controlBudget (k : ℕ) : ℕ := 27*k^3+67*k^2+31*k+23

theorem controlBudget_le_clock (k : ℕ) : controlBudget k≤clock k := by
  unfold controlBudget clock
  nlinarith only [Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]

end NLAExactPivotDeterminantDraft
