module

/- Charged root setup and exact cached-pointer values. -/
public import SpectralRegularisation.Implementation.ToomRootProgramWork

@[expose] public section

noncomputable section
namespace NLAToomRootSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomRootProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b < 11)
    (hBlock : block k b = call k b next (program assignments)) (s : MachineState)
    (hpc : s.pc = address k b) :
    execute (rootProgram k) (assignments.length+1) s = some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory = s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers = s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hOut : ∀ a ∈ assignments, r ≠ destination a) :
    (prepared k b next assignments s).indices r = s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside assignments {s with pc := 0} r hOut

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 1004 = s.indices 0 ∧
    (run cacheAssignments s).indices 1005 = s.indices 15 ∧
    (run cacheAssignments s).indices 1006 = s.indices 16 ∧
    (run cacheAssignments s).indices 1007 = s.indices 17 ∧
    (run cacheAssignments s).indices 1008 = s.indices 18 := by
  simp [run,cacheAssignments,applyAssignment,destination,value]

theorem leftPad_values (s : MachineState) :
    (run leftPadAssignments s).indices 0 = s.indices 64 ∧
    (run leftPadAssignments s).indices 1 = s.indices 1004 ∧
    (run leftPadAssignments s).indices 16 = s.indices 1005 ∧
    (run leftPadAssignments s).indices 17 = s.indices 1008 := by
  simp [run,leftPadAssignments,applyAssignment,destination,value]

theorem rightPad_values (s : MachineState) :
    (run rightPadAssignments s).indices 0 = s.indices 64 ∧
    (run rightPadAssignments s).indices 1 = s.indices 1004 ∧
    (run rightPadAssignments s).indices 16 = s.indices 1006 ∧
    (run rightPadAssignments s).indices 17 = s.indices 1008+2*s.indices 64 := by
  simp [run,rightPadAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem controller_values (s : MachineState) :
    (run controllerAssignments s).indices 1001 = s.indices 1008 ∧
    (run controllerAssignments s).indices 1000 = s.indices 1008+64*s.indices 64 ∧
    (run controllerAssignments s).indices 1002 = 0 := by
  simp [run,controllerAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem crop_values (s : MachineState) :
    (run cropAssignments s).indices 0 = 2*(2*s.indices 1004-1) ∧
    (run cropAssignments s).indices 15 = s.indices 1008+4*s.indices 64 ∧
    (run cropAssignments s).indices 16 = s.indices 1007 := by
  simp [run,cropAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem cache_frame (s : MachineState) (r : ℕ) (hr : 1009 ≤ r) :
    (run cacheAssignments s).indices r = s.indices r := by
  apply run_index_outside
  simp [cacheAssignments,destination]
  omega

theorem other_setup_frame (assignments : List Assignment) (s : MachineState) (r : ℕ) (hr : 1004 ≤ r)
    (hWhich : assignments = leftPadAssignments ∨ assignments = rightPadAssignments ∨
      assignments = controllerAssignments ∨ assignments = cropAssignments) :
    (run assignments s).indices r = s.indices r := by
  rcases hWhich with rfl|rfl|rfl|rfl <;> apply run_index_outside <;>
    simp [leftPadAssignments,rightPadAssignments,controllerAssignments,cropAssignments,destination] <;> omega

end NLAToomRootSetup
