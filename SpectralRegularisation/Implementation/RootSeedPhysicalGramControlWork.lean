module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramStateWork

@[expose] public section

/-! Guard steps and interfaces for the fixed physical Gram--Schmidt loops. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramControl
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram

theorem guard_execution (b left right yes no : ℕ) (hb : b < 15)
    (hBlock : block b = [.indexBranchLT left right yes no])
    (s : MachineState) (hp : s.pc = address b) :
    execute gramProgram 1 s =
      some {s with pc := if s.indices left < s.indices right then yes else no} := by
  have hFetch : gramProgram[s.pc]? = some (.indexBranchLT left right yes no) := by
    rw [hp,program_split b hb,hBlock,←beforeBlocks_length b hb]
    simpa only [List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks b) (afterBlocks b) (.indexBranchLT left right yes no)
  simp [execute,step,hFetch]

theorem outer_guard (s : MachineState) (hp : s.pc = address 1) :
    execute gramProgram 1 s = some {s with
      pc := if s.indices 92010 < s.indices 92000 then address 2 else address 13} :=
  guard_execution 1 92010 92000 (address 2) (address 13) (by decide) rfl s hp

theorem column_guard (s : MachineState) (hp : s.pc = address 3) :
    execute gramProgram 1 s = some {s with
      pc := if s.indices 92023 < s.indices 92000 then address 4 else address 5} :=
  guard_execution 3 92023 92000 (address 4) (address 5) (by decide) rfl s hp

theorem inner_guard (s : MachineState) (hp : s.pc = address 6) :
    execute gramProgram 1 s = some {s with
      pc := if s.indices 92011 < s.indices 92010 then address 7 else address 10} :=
  guard_execution 6 92011 92010 (address 7) (address 10) (by decide) rfl s hp

theorem callResult_pc (b next : ℕ) (s : MachineState) :
    (callResult b next s).pc = address next := rfl

theorem callResult_memory (b next : ℕ) (s : MachineState) :
    (callResult b next s).memory = s.memory := rfl

theorem callResult_indices (b next : ℕ) (s : MachineState) :
    (callResult b next s).indices = s.indices := rfl

theorem callResult_registers (b next : ℕ) (s : MachineState) :
    (callResult b next s).registers = s.registers := rfl

theorem matrix_word_in_prefix (n source frontier i j : ℕ)
    (hSpan : source+2*(n*n) ≤ frontier) (hi : i < n) (hj : j < n) :
    source+2*(i*n+j)+1 < frontier := by
  have hm : (i+1)*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  nlinarith

theorem output_row_before_reference (n output j : ℕ) (hj : j < n) :
    output+2*n*j+2*n ≤ output+2*(n*n) := by
  have hm : (j+1)*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  nlinarith

end NLARootSeedPhysicalGramControl
end
