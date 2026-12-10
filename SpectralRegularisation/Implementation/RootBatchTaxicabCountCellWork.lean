module

public import SpectralRegularisation

@[expose] public section

/-! Fixed pass after the four nearest-neighbour sweeps. The source pointers
114002 and 114003 address paired real words for the normalized squared norms.
Pointer 114300 addresses one real gap per label. The pass writes paired
score words at 114011 and increments 114013 on a strict comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NLARootBatchTaxicabCount
open DeterministicSpectralRegularisation

def program : Program := [
  .indexLiteral 131405 1 1, .indexLiteral 131406 2 2,
  .indexLiteral 131407 0 3, .indexLiteral 114013 0 4, .indexLiteral 131408 0 5,
  .indexAdd 131401 114002 131407 6, .indexAdd 131402 114003 131407 7,
  .indexAdd 131403 114300 131407 8, .indexAdd 131404 31 131407 9,
  .indexAdd 114011 31 131407 10, .mul 131400 114001 114001 11,
  .literal 131416 0 12,
  .indexBranchLT 131408 0 13 29,
  .read 131410 131401 14, .read 131411 131402 15, .read 131412 131403 16,
  .mul 131413 131410 131411 17, .mul 131414 131412 131412 18,
  .div 131415 131413 131414 19, .write 131404 131415 20,
  .indexAdd 131404 131404 131405 21, .write 131404 131416 22,
  .branchLT 131400 131415 23 24, .indexAdd 114013 114013 131405 24,
  .indexAdd 131404 131404 131405 25, .indexAdd 131401 131401 131406 26,
  .indexAdd 131402 131402 131406 27, .indexAdd 131403 131403 131405 28,
  .indexAdd 131408 131408 131405 12,
  .indexAdd 31 131404 131407 30, .halt]

def quotient (s : MachineState) : ℝ :=
  s.memory (s.indices 131401) * s.memory (s.indices 131402) / (s.memory (s.indices 131403))^2

def readState (s : MachineState) : MachineState :=
  {s with
    pc := 16
    registers := Function.update (Function.update (Function.update
      s.registers 131410 (s.memory (s.indices 131401))) 131411 (s.memory (s.indices 131402)))
      131412 (s.memory (s.indices 131403))}

def scoreState (s : MachineState) : MachineState :=
  {readState s with
    pc := 19
    registers := Function.update (Function.update (Function.update
      (readState s).registers 131413 (s.memory (s.indices 131401)*s.memory (s.indices 131402)))
      131414 ((s.memory (s.indices 131403))^2)) 131415 (quotient s)}

def writeState (s : MachineState) : MachineState :=
  {scoreState s with
    pc := 22
    indices := Function.update s.indices 131404 (s.indices 131404+1)
    memory := Function.update (Function.update s.memory (s.indices 131404) (quotient s))
      (s.indices 131404+1) 0}

def increment (s : MachineState) : ℕ := if s.registers 131400 < quotient s then 1 else 0

def counted (s : MachineState) : MachineState :=
  {writeState s with
    pc := 24
    indices := Function.update (writeState s).indices 114013 (s.indices 114013 + increment s)}

def advanced (s : MachineState) : MachineState :=
  {counted s with
    pc := 12
    indices := Function.update (Function.update (Function.update
      (Function.update (Function.update (counted s).indices
      131404 (s.indices 131404+2)) 131401 (s.indices 131401+2))
      131402 (s.indices 131402+2)) 131403 (s.indices 131403+1)) 131408 (s.indices 131408+1)}

theorem read_row (s : MachineState) (pc : s.pc = 13) :
    execute program 3 s = some (readState s) := by
  simp [execute, step, program, pc, readState]

theorem calculate_row (s : MachineState) (nz : s.memory (s.indices 131403) ≠ 0) :
    execute program 3 (readState s) = some (scoreState s) := by
  simp [execute, step, program, readState, scoreState, quotient, pow_two, nz]

theorem write_row (s : MachineState) (one : s.indices 131405 = 1) (zero : s.registers 131416 = 0) :
    execute program 3 (scoreState s) = some (writeState s) := by
  simp [execute, step, program, scoreState, readState, writeState, one, zero]

theorem count_row (s : MachineState) (one : s.indices 131405 = 1) :
    ∃ k, k ≤ 2 ∧ execute program k (writeState s) = some (counted s) := by
  by_cases h : s.registers 131400 < quotient s
  · refine ⟨2, by decide, ?_⟩
    simp [execute, step, program, writeState, scoreState, readState, counted, increment, h, one]
  · refine ⟨1, by decide, ?_⟩
    simp [execute, step, program, writeState, scoreState, readState, counted, increment, h]

theorem advance_row (s : MachineState) (one : s.indices 131405 = 1) (two : s.indices 131406 = 2) :
    execute program 5 (counted s) = some (advanced s) := by
  simp [execute, step, program, counted, writeState, scoreState, readState, advanced, one, two]

theorem row_execution (s : MachineState) (pc : s.pc = 13) (nz : s.memory (s.indices 131403) ≠ 0)
    (one : s.indices 131405 = 1) (two : s.indices 131406 = 2) (zero : s.registers 131416 = 0) :
    ∃ k, k ≤ 16 ∧ execute program k s = some (advanced s) := by
  obtain ⟨k, cost, test⟩ := count_row s one
  refine ⟨3+(3+(3+(k+5))), by omega, ?_⟩
  rw [execute_add, read_row s pc, Option.bind_some, execute_add, calculate_row s nz,
    Option.bind_some, execute_add, write_row s one zero, Option.bind_some,
    execute_add, test, Option.bind_some, advance_row s one two]

end NLARootBatchTaxicabCount
end
