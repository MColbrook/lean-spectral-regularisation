module

public import SpectralRegularisation.Implementation.RootSeedPrefixBudgetWork

@[expose] public section

/-! Exact coefficient-allocation frontier and a fixed quadratic bound.
The raw input pointer remains explicit; the cap states the needed input
pointer profile rather than assuming a universal bound on an address. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixFrontier
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPrefixProgram NLARootSeedCoefficientMatrixMachine

def coefficientCap (q R : ℕ) : ℕ := 70+3*NLARootSeedInverseWorkspace.workspaceCoefficient q R

theorem coefficient_frontier_exact (q R : ℕ) (initial : MachineState) :
    coefficientFrontier q R initial=4*initial.indices 15+66*(initial.indices 0)^2+
      12*initial.indices 0+4+3*NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 := by
  rcases NLARootSeedAllocatedMachine.allocator_values initial with ⟨h0,_,_,_,_,_,h20,_,_,_,h24⟩
  unfold coefficientFrontier workspaceEnd inverseBase productBase upperBase reverseBase polynomialFrontier
  simp only [h0,h20,h24]
  unfold NLARootSeedAllocatedMachine.matrixSpan NLARootSeedAllocatedMachine.vectorSpan
  ring

theorem coefficient_frontier_bound (q R : ℕ) (initial : MachineState) :
    coefficientFrontier q R initial ≤ 4*initial.indices 15+
      (66+3*NLARootSeedInverseWorkspace.workspaceCoefficient q R)*(initial.indices 0+1)^2 := by
  rw [coefficient_frontier_exact]
  nlinarith

theorem coefficient_frontier_profile (q R : ℕ) (initial : MachineState)
    (hPointer : initial.indices 15 ≤ (initial.indices 0+1)^2) :
    coefficientFrontier q R initial ≤ coefficientCap q R*(initial.indices 0+1)^2 := by
  have hh:=coefficient_frontier_bound q R initial
  unfold coefficientCap
  nlinarith

end NLARootSeedPrefixFrontier
end
