module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantClockDraftWork

@[expose] public section

/-! Arithmetic bounds on the lengths of the basic blocks used in a pivot stage. -/
namespace NLAExactPivotDeterminantDraft

def copyClock (k : ℕ) : ℕ := 14*k*k+17

def pivotClock (k : ℕ) : ℕ := 27*k*k+53*k+30

theorem pivotClock_blocks (k : ℕ) :
    (12*k+3)+(21*k+5)+19+(k*(27*k+20)+1)+2=pivotClock k := by
  unfold pivotClock
  ring

theorem exhausted_search_clock (k : ℕ) : 12*k+10 ≤ pivotClock k := by
  unfold pivotClock
  nlinarith only [Nat.zero_le (k*k),Nat.zero_le k]

theorem stage_clock_envelope (k : ℕ) : copyClock k+k*pivotClock k+6 ≤ controlBudget k := by
  unfold copyClock pivotClock controlBudget
  nlinarith only [Nat.zero_le k]

theorem stages_le_cubic_clock (k : ℕ) : copyClock k+k*pivotClock k+6 ≤ clock k :=
  (stage_clock_envelope k).trans (controlBudget_le_clock k)

end NLAExactPivotDeterminantDraft
