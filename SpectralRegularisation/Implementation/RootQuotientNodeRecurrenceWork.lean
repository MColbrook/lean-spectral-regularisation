module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork
public import SpectralRegularisation.Implementation.RootQuotientTreeMassWork

@[expose] public section

/-! Exact finite node-count recurrences for the dyadic tree.
No identification with an executed DFS or pop count is made here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientTraversalCost
open scoped BigOperators
open NLAQuotientProductBFSShape

theorem total_nodes_positive (h : ℕ) : 0 < totalNodes h := by
  unfold totalNodes
  rw [Finset.sum_range_succ']
  simp only [levelNodes]
  omega

theorem total_nodes_base (h : ℕ) (hh : h ≤ 5) : totalNodes h=1 := by
  simp [totalNodes,depth_base h hh,levelNodes]

theorem total_nodes_step (h : ℕ) (hh : 6 ≤ h) :
    totalNodes h=1+transformLength h*totalNodes (nextExponent h) := by
  unfold totalNodes
  rw [depth_step h hh,Finset.sum_range_succ']
  simp only [levelNodes]
  rw [←Finset.mul_sum]
  omega

theorem total_nodes_step_sub (h : ℕ) (hh : 6 ≤ h) :
    totalNodes h-1=transformLength h*totalNodes (nextExponent h) := by
  rw [total_nodes_step h hh]
  omega

theorem children_sub_budget (L h : ℕ) :
    L*(totalNodes h-1)+L=L*totalNodes h := by
  have hp := total_nodes_positive h
  have hs : totalNodes h-1+1=totalNodes h := Nat.sub_add_cancel (by omega)
  calc
    _ = L*(totalNodes h-1+1) := by ring
    _ = L*totalNodes h := by rw [hs]

end NLARootQuotientTraversalCost
end
