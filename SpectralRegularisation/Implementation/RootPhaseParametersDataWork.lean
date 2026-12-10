module

public import SpectralRegularisation.Implementation.RootPhaseParametersMathWork

@[expose] public section

/-! Exact approved raw output contract. All norm/root/trace/cost data are
absent from inputs; every integer floor/ceiling property is a conclusion. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParameters
open DeterministicSpectralRegularisation

structure Result (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  reals : final.registers=initial.registers
  indices : ∀ i,i≠107700 → i≠107710 → (i<107801 ∨ 108000 ≤ i) →
    final.indices i=initial.indices i
  dimension : final.indices 0=initial.indices 0
  depth : final.indices 107800=initial.indices 107800
  m_value : final.indices 107700=phaseM (initial.indices 0) (initial.indices 107800)
  k_value : final.indices 107710=phaseK (initial.indices 0)
  m_positive : 1 ≤ final.indices 107700
  m_upper : final.indices 107700 ≤ initial.indices 0
  k_positive : 1 ≤ final.indices 107710
  k_upper : final.indices 107710 ≤ initial.indices 0
  depth_zero_window : initial.indices 107800=0 →
    (final.indices 107700)^1000 ≤ (initial.indices 0)^947 ∧
      (initial.indices 0)^947 < (final.indices 107700+1)^1000
  depth_zero_largest : initial.indices 107800=0 →
    ∀ j : ℕ,j^1000 ≤ (initial.indices 0)^947 → j ≤ final.indices 107700
  depth_one_window : initial.indices 107800=1 →
    (final.indices 107700)^50 ≤ (initial.indices 0)^39 ∧
      (initial.indices 0)^39 < (final.indices 107700+1)^50
  depth_one_largest : initial.indices 107800=1 →
    ∀ j : ℕ,j^50 ≤ (initial.indices 0)^39 → j ≤ final.indices 107700
  terminal_m : 2 ≤ initial.indices 107800 → final.indices 107700=1
  k_feasible : (initial.indices 0)^25 ≤ (final.indices 107710)^144
  k_minimal : ∀ j : ℕ,j < final.indices 107710 → j^144 < (initial.indices 0)^25
  k_least : ∀ j : ℕ,(initial.indices 0)^25 ≤ j^144 → final.indices 107710 ≤ j

end NLARootPhaseParameters
end
