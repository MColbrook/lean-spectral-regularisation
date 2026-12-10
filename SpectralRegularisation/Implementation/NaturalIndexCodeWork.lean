module

/- Charged straight-line index-register setup for ordinary fixed programs.
   There is no quotient, indirect jump, or data-dependent code generation. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLANaturalIndexCode

open DeterministicSpectralRegularisation

inductive Assignment where
  | literal (destination value : ℕ)
  | add (destination left right : ℕ)
  | sub (destination left right : ℕ)
  | mul (destination left right : ℕ)
  deriving DecidableEq

def destination : Assignment → ℕ
  | .literal d _ | .add d _ _ | .sub d _ _ | .mul d _ _ => d

def value (a : Assignment) (indices : ℕ → ℕ) : ℕ :=
  match a with
  | .literal _ v => v
  | .add _ l r => indices l + indices r
  | .sub _ l r => indices l - indices r
  | .mul _ l r => indices l * indices r

def instruction (a : Assignment) (next : ℕ) : Instruction :=
  match a with
  | .literal d v => .indexLiteral d v next
  | .add d l r => .indexAdd d l r next
  | .sub d l r => .indexSub d l r next
  | .mul d l r => .indexMul d l r next

def applyAssignment (a : Assignment) (s : MachineState) : MachineState :=
  { s with pc := s.pc + 1, indices := Function.update s.indices (destination a) (value a s.indices) }

def code : List Assignment → ℕ → Program
  | [], _ => []
  | a :: tail, start => instruction a (start + 1) :: code tail (start + 1)

def run : List Assignment → MachineState → MachineState
  | [], s => s
  | a :: tail, s => run tail (applyAssignment a s)

theorem code_length (assignments : List Assignment) (start : ℕ) :
    (code assignments start).length = assignments.length := by
  induction assignments generalizing start with
  | nil => rfl
  | cons a tail ih => simp [code, ih]

theorem run_pc (assignments : List Assignment) (s : MachineState) :
    (run assignments s).pc = s.pc + assignments.length := by
  induction assignments generalizing s with
  | nil => simp [run]
  | cons a tail ih => simp [run, ih, applyAssignment]; omega

theorem run_memory (assignments : List Assignment) (s : MachineState) :
    (run assignments s).memory = s.memory := by
  induction assignments generalizing s with
  | nil => rfl
  | cons a tail ih => simpa [run, applyAssignment] using ih (applyAssignment a s)

theorem run_reals (assignments : List Assignment) (s : MachineState) :
    (run assignments s).registers = s.registers := by
  induction assignments generalizing s with
  | nil => rfl
  | cons a tail ih => simpa [run, applyAssignment] using ih (applyAssignment a s)

theorem run_index_outside (assignments : List Assignment) (s : MachineState) (i : ℕ)
    (hi : ∀ a ∈ assignments, i ≠ destination a) :
    (run assignments s).indices i = s.indices i := by
  induction assignments generalizing s with
  | nil => rfl
  | cons a tail ih =>
    rw [run, ih (applyAssignment a s) (fun b hb => hi b (List.mem_cons_of_mem a hb))]
    exact Function.update_of_ne (hi a (by simp)) _ _

/-- Each assignment is one actual ordinary index instruction, in an arbitrary
    caller prefix/suffix, with its absolute successor computed at compile time. -/
theorem code_execute (assignments : List Assignment) (before after : Program)
    (s : MachineState) (hpc : s.pc = before.length) :
    execute (before ++ code assignments before.length ++ after) assignments.length s =
      some (run assignments s) := by
  induction assignments generalizing before s with
  | nil => simp [code, run, execute]
  | cons a tail ih =>
    let p := before ++ code (a :: tail) before.length ++ after
    have hFetch : p[s.pc]? = some (instruction a (s.pc + 1)) := by
      rw [hpc]
      simpa [p, code, List.append_assoc] using instruction_at_prefix before
        (code tail (before.length + 1) ++ after) (instruction a (before.length + 1))
    have hStep : execute p 1 s = some (applyAssignment a s) := by
      cases a <;> simp [execute, step, hFetch, instruction, applyAssignment, destination, value]
    let tailBefore := before ++ [instruction a (before.length + 1)]
    have hp : (applyAssignment a s).pc = tailBefore.length := by
      simp [applyAssignment, tailBefore, hpc]
    have hTail := ih tailBefore (applyAssignment a s) hp
    have hProgram : p = tailBefore ++ code tail tailBefore.length ++ after := by
      simp [p, code, tailBefore, List.append_assoc]
    change execute p (tail.length + 1) s = _
    rw [show tail.length + 1 = 1 + tail.length by omega, execute_add, hStep,
      Option.bind_some, hProgram]
    exact hTail

def program (assignments : List Assignment) : Program := code assignments 0 ++ [.halt]

theorem program_length (assignments : List Assignment) :
    (program assignments).length = assignments.length + 1 := by
  simp [program, code_length]

theorem program_correct (assignments : List Assignment) (s : MachineState) (hpc : s.pc = 0) :
    execute (program assignments) assignments.length s = some (run assignments s) ∧
      Halted (program assignments) (run assignments s) ∧
      (run assignments s).pc = assignments.length := by
  have he := code_execute assignments [] [.halt] s hpc
  have hp : (run assignments s).pc = assignments.length := by rw [run_pc, hpc, Nat.zero_add]
  refine ⟨by simpa [program] using he, ?_, hp⟩
  change (program assignments)[(run assignments s).pc]? = some .halt
  rw [hp]
  simpa [program, code_length] using instruction_at_prefix (code assignments 0) [] .halt

theorem applyAssignment_relocate (a : Assignment) (offset : ℕ) (s : MachineState) :
    applyAssignment a (relocateState offset s) = relocateState offset (applyAssignment a s) := by
  simp [applyAssignment, relocateState, Nat.add_assoc]

theorem run_relocate (assignments : List Assignment) (offset : ℕ) (s : MachineState) :
    run assignments (relocateState offset s) = relocateState offset (run assignments s) := by
  induction assignments generalizing s with
  | nil => rfl
  | cons a tail ih => rw [run, applyAssignment_relocate, ih, run]

theorem program_in_caller (before after : Program) (stop : Instruction)
    (assignments : List Assignment) (s : MachineState) (hpc : s.pc = before.length) :
    execute (embedProgram before (program assignments) after stop) assignments.length s =
        some (run assignments s) ∧
      (embedProgram before (program assignments) after stop)[(run assignments s).pc]? = some stop := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨he,hh,_⟩ := program_correct assignments source rfl
  have hStart : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  have hFinal : relocateState before.length (run assignments source) = run assignments s := by
    rw [← run_relocate, hStart]
  constructor
  · have h := embedProgram_execute before (program assignments) after stop assignments.length source _ he
    simpa only [hStart,hFinal] using h
  · simpa only [hFinal] using embedProgram_halt_target before (program assignments) after stop _ hh

end NLANaturalIndexCode
