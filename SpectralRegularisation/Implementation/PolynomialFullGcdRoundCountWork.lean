module

public import SpectralRegularisation.Implementation.PolynomialFullGcdStepWork
public import SpectralRegularisation.Implementation.RecursionLevelBudgetWork

@[expose] public section

/-! Ghost iteration bound for the balanced outer Euclidean chain.
The ceil-halving logarithm helper is reused from NLARecursionLevelBudget.
No execute trace or per-round cost is inferred by this mathematical lemma. -/
noncomputable section
namespace NLAPolynomialFullGcdRoundCount
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
variable {K : Type*} [Field K]
local instance scalarDecidableEq : DecidableEq K := Classical.decEq K

def outerRounds (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) : ℕ :=
  if hd : (halfPair f g).2 = 0 then 1 else
    outerRounds (continuedPair f g).1 (continuedPair f g).2
      (continued_first_nonzero f g hd) (continued_degree_order f g hd)+1
termination_by f.natDegree
decreasing_by exact continued_size_lt f g hd

theorem outerRounds_positive (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    0 < outerRounds f g hf hOrder := by
  rw [outerRounds]
  split <;> omega

theorem outerRounds_le_clog (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    outerRounds f g hf hOrder ≤ Nat.clog 2 (f.natDegree+1)+1 := by
  rw [outerRounds]
  split_ifs with hd
  · omega
  · have progress:=continued_size_half f g hd
    have hP : 2 ≤ f.natDegree+1 := by omega
    have ha : (continuedPair f g).1.natDegree+1 ≤ (f.natDegree+1)-(f.natDegree+1)/2 := by omega
    have depths:=NLARecursionLevelBudget.child_clog_decrease (f.natDegree+1)
      ((continuedPair f g).1.natDegree+1) ((continuedPair f g).1.natDegree+1) hP ha ha
    have ih:=outerRounds_le_clog (continuedPair f g).1 (continuedPair f g).2
      (continued_first_nonzero f g hd) (continued_degree_order f g hd)
    omega
termination_by f.natDegree
decreasing_by exact continued_size_lt f g hd

end NLAPolynomialFullGcdRoundCount
end
