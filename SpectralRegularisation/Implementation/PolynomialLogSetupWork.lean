module

public import SpectralRegularisation.Implementation.PolynomialLogProgramWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialLogProgram

def prepared (k b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run assignments {s with pc := 0})

theorem setup_execution (k b next : ℕ) (assignments : List Assignment) (hb : b<11)
    (hBlock : block k b=call k b next (program assignments)) (s : MachineState) (hpc : s.pc=address k b) :
    execute (rootProgram k) (assignments.length+1) s=some (prepared k b next assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call k b next (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).memory=s.memory := run_memory assignments {s with pc := 0}

theorem setup_registers (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).registers=s.registers := run_reals assignments {s with pc := 0}

theorem setup_index (k b next r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hNot : ∀ a∈assignments, r≠destination a) :
    (prepared k b next assignments s).indices r=s.indices r := run_index_outside assignments {s with pc := 0} r hNot

theorem cache_values (s : MachineState) :
    (run cacheAssignments s).indices 4500=s.indices 0 ∧
    (run cacheAssignments s).indices 4501=s.indices 1 ∧
    (run cacheAssignments s).indices 4502=s.indices 15 ∧
    (run cacheAssignments s).indices 4503=s.indices 16 ∧
    (run cacheAssignments s).indices 4504=s.indices 17 ∧
    (run cacheAssignments s).indices 1041=s.indices 0 ∧
    (run cacheAssignments s).indices 1042=s.indices 1 ∧
    (run cacheAssignments s).indices 1040=s.indices 15 ∧
    (run cacheAssignments s).indices 1026=s.indices 17 := by
  simp [cacheAssignments,run,applyAssignment,destination,value]

theorem derivative_values (k : ℕ) (s : MachineState) :
    (run (derivativeAssignments k) s).indices 4510=s.indices 1024 ∧
    (run (derivativeAssignments k) s).indices 4511=2 ∧
    (run (derivativeAssignments k) s).indices 4512=67*k+10 ∧
    (run (derivativeAssignments k) s).indices 4514=s.indices 4504+s.indices 1024*(67*k+10) ∧
    (run (derivativeAssignments k) s).indices 0=s.indices 1024 ∧
    (run (derivativeAssignments k) s).indices 15=s.indices 4504 ∧
    (run (derivativeAssignments k) s).indices 16=s.indices 4504+s.indices 1024*(67*k+10) := by
  simp [derivativeAssignments,run,applyAssignment,destination,value]

theorem pad_values (s : MachineState) (hTwo : s.indices 4511=2) :
    (run padAssignments s).indices 4516=2*s.indices 4510 ∧
    (run padAssignments s).indices 4517=s.indices 4514+2*s.indices 4510 ∧
    (run padAssignments s).indices 1=s.indices 0 ∧
    (run padAssignments s).indices 0=s.indices 4510 ∧
    (run padAssignments s).indices 16=s.indices 4514 ∧
    (run padAssignments s).indices 17=s.indices 4514+2*s.indices 4510 := by
  simp [padAssignments,run,applyAssignment,destination,value,hTwo,Nat.mul_comm]

theorem product_values (s : MachineState) (hTwo : s.indices 4511=2)
    (hTwice : s.indices 4516=2*s.indices 4510) :
    (run productAssignments s).indices 4519=s.indices 4517+2*s.indices 4510 ∧
    (run productAssignments s).indices 4520=s.indices 4504+2*s.indices 4510 ∧
    (run productAssignments s).indices 0=s.indices 4510 ∧
    (run productAssignments s).indices 1=s.indices 4510 ∧
    (run productAssignments s).indices 15=s.indices 4504+2*s.indices 4510 ∧
    (run productAssignments s).indices 16=s.indices 4517 ∧
    (run productAssignments s).indices 17=s.indices 4517+2*s.indices 4510 ∧
    (run productAssignments s).indices 18=s.indices 4517+2*s.indices 4510+4*s.indices 4510 := by
  simp [productAssignments,run,applyAssignment,destination,value,hTwo,hTwice]; omega

theorem integration_values (s : MachineState) :
    (run integrationAssignments s).indices 0=s.indices 4501-1 ∧
    (run integrationAssignments s).indices 15=s.indices 4519 ∧
    (run integrationAssignments s).indices 16=s.indices 4503 := by
  simp [integrationAssignments,run,applyAssignment,destination,value]

theorem setup_high_frame (k b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments=cacheAssignments ∨ assignments=derivativeAssignments k ∨ assignments=padAssignments ∨
      assignments=productAssignments ∨ assignments=integrationAssignments) :
    ∀ r, 4530≤r → (prepared k b next assignments s).indices r=s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,derivativeAssignments,padAssignments,productAssignments,integrationAssignments,destination] <;> omega

end NLAPolynomialLogSetup
