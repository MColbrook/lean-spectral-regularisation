module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixBridgeWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientAllocatedMachine
open DeterministicSpectralRegularisation NLARootSeedStages
open scoped Matrix.Norms.L2Operator

def sources (q R : ℕ) (inverseProgram : Program) : List Program :=
  [NLARootSeedAllocatedMachine.allocatedProgram inverseProgram,
    NLARootSeedCoefficientMatrixMachine.coefficientMatrixProgram q R inverseProgram]

def coefficientAllocatedProgram (q R : ℕ) (inverseProgram : Program) : Program :=
  stagesProgram (sources q R inverseProgram)

structure Output (q R : ℕ) (s f : MachineState) : Prop where
  stage_witness : ∃ (mid : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
    NLARootSeedAllocatedMachine.Output q R s mid pairs ∧
      NLARootSeedCoefficientMatrixMachine.Output q R {mid with pc:=0} f
  count : f.indices 0=s.indices 0
  indices : ∀ i, 66600 ≤ i → f.indices i=s.indices i
  reals : ∀ r, 89 ≤ r → f.registers r=s.registers r

theorem coefficientAllocated_clock_bound (n t u : ℕ) (C : ℝ)
    (ht : (t:ℝ) ≤ (C+1100)*((n+1:ℕ):ℝ)^(3:ℕ))
    (hu : (u:ℝ) ≤ (C+500)*((n+1:ℕ):ℝ)^(3:ℕ)) :
    ((t+1+u+1:ℕ):ℝ) ≤ (2*C+1700)*((n+1:ℕ):ℝ)^(3:ℕ) := by
  have hOne : (1:ℝ) ≤ ((n+1:ℕ):ℝ)^3 := by
    exact_mod_cast (show 1 ≤ (n+1)^3 by have hh : 0 < (n+1)^3 := pow_pos (by omega) 3; omega)
  push_cast at ht hu hOne ⊢
  nlinarith

end NLARootSeedCoefficientAllocatedMachine
end
