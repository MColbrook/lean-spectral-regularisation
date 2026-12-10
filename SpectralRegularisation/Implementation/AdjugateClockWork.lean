module

public import SpectralRegularisation.Implementation.AdjugateOuterProgressWork
public import SpectralRegularisation.Implementation.AdjugateLayoutWork

@[expose] public section

namespace NLAAdjugateClock
open NLAAdjugateLayout NLAAdjugateOuterProgress NLAAdjugateInnerLoop

def wholeBudget (k : ℕ) : ℕ := rowBudget k*k+23+(12*(k*k)+11)+(3*k+13)+8

theorem assembled_bound (k tTable tMaximum tSelection : ℕ)
 (hTable : tTable ≤ rowBudget k*k+23) (hMaximum : tMaximum ≤ 12*(k*k)+11)
 (hSelection : tSelection ≤ 3*k+13) :
 tTable+(tMaximum+(tSelection+8)) ≤ wholeBudget k := by unfold wholeBudget;omega

theorem wholeBudget_le_cofactorBudget (k : ℕ) : wholeBudget k ≤ cofactorBudget k := by
 unfold wholeBudget rowBudget roundBudget cofactorBudget
 nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)]

theorem wholeBudget_le_fifth (k : ℕ) : wholeBudget k ≤ 1000*(k+1)^5 :=
 (wholeBudget_le_cofactorBudget k).trans (cofactorBudget_le_fifth k)

end NLAAdjugateClock
