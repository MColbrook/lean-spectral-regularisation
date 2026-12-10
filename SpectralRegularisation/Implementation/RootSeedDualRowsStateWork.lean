module

public import SpectralRegularisation.Implementation.RootSeedDualRowsProgramWork

@[expose] public section

/-! Exact ordinary setup states for the executed squared-sum and in-place
scalar-division kernels used to construct the physical GS dual. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedDualRowsProgram

def sumState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 94604 (s.indices 94603*s.indices 94607))
      59001 (s.indices 94621+s.indices 94603*s.indices 94607))
      94605 (s.indices 94622+s.indices 94603*s.indices 94607))
      59000 (s.indices 94620+s.indices 94690)) 59002 1}

def scaleState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices
      15 (s.indices 94605+s.indices 94690)) 16 (s.indices 94620+s.indices 94690)
    registers := Function.update (Function.update s.registers 8 (s.registers 64)) 9 0}

def advanceState (s : MachineState) : MachineState :=
  {s with
    pc := 1
    indices := Function.update s.indices 94603 (s.indices 94603+s.indices 94691)}

theorem sumSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute sumSetup 5 s = some (sumState s) ∧ Halted sumSetup (sumState s) := by
  simp [execute,step,sumSetup,sumState,hp,Halted]

theorem scaleSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute scaleSetup 4 s = some (scaleState s) ∧ Halted scaleSetup (scaleState s) := by
  simp [execute,step,scaleSetup,scaleState,hp,Halted]

theorem rowAdvance_execution (s : MachineState) (hp : s.pc = 0) :
    execute rowAdvance 1 s = some (advanceState s) ∧ Halted rowAdvance (advanceState s) := by
  simp [execute,step,rowAdvance,advanceState,hp,Halted]

theorem scale_scalar (s : MachineState) :
    NLAPolynomialDegree.leadingValue (scaleState s) = ((s.registers 64:ℝ):ℂ) := by
  apply Complex.ext <;> simp [scaleState,NLAPolynomialDegree.leadingValue]

theorem initial_values (s : MachineState) :
    (run initialAssignments s).indices 94690 = 0 ∧
      (run initialAssignments s).indices 94691 = 1 ∧
      (run initialAssignments s).indices 94692 = 2 ∧
      (run initialAssignments s).indices 94603 = 0 ∧
      (run initialAssignments s).indices 94607 = 2*s.indices 94620 ∧
      (run initialAssignments s).indices 94620 = s.indices 94620 ∧
      (run initialAssignments s).indices 94621 = s.indices 94621 ∧
      (run initialAssignments s).indices 94622 = s.indices 94622 := by
  simp [initialAssignments,run,applyAssignment,destination,value,Nat.mul_comm]

theorem initial_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i < 94600 ∨ 94700 ≤ i) :
    (run initialAssignments s).indices i = s.indices i := by
  apply run_index_outside
  intro a ha
  simp [initialAssignments] at ha
  rcases ha with ha | ha | ha | ha | ha <;> subst a <;> simp only [destination] <;> omega

end NLARootSeedDualRowsState
end
