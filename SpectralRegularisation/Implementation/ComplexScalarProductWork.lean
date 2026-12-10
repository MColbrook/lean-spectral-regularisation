module

public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAComplexScalarProduct

open DeterministicSpectralRegularisation

def complexWord (memory : ℕ → ℝ) (base : ℕ) : ℂ := ⟨memory base, memory (base + 1)⟩

/-- Ordinary-memory scalar leaf for the recursive matrix product. Integer
registers16/17/18 hold the two input and output first-word addresses. -/
def scalarProductProgram : Program := [
  .indexLiteral 1 1 1,
  .read 0 16 2,
  .indexAdd 3 16 1 3,
  .read 1 3 4,
  .read 2 17 5,
  .indexAdd 3 17 1 6,
  .read 3 3 7,
  .mul 4 0 2 8,
  .mul 5 1 3 9,
  .sub 4 4 5 10,
  .mul 6 0 3 11,
  .mul 7 1 2 12,
  .add 6 6 7 13,
  .write 18 4 14,
  .indexAdd 3 18 1 15,
  .write 3 6 16,
  .halt]

theorem scalarProductProgram_length : scalarProductProgram.length = 17 := by rfl

def loaded (s : MachineState) : MachineState :=
  let a := complexWord s.memory (s.indices 16)
  let b := complexWord s.memory (s.indices 17)
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 17 + 1)
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 0 a.re) 1 a.im) 2 b.re) 3 b.im}

theorem loaded_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scalarProductProgram 7 s = some (loaded s) := by
  simp [execute, step, scalarProductProgram, hpc, loaded, complexWord]

def fields (s : MachineState) : MachineState :=
  let re := Function.update s.registers 4 (s.registers 0 * s.registers 2)
  let re := Function.update re 5 (s.registers 1 * s.registers 3)
  let re := Function.update re 4 (s.registers 0 * s.registers 2 - s.registers 1 * s.registers 3)
  let re := Function.update re 6 (s.registers 0 * s.registers 3)
  let re := Function.update re 7 (s.registers 1 * s.registers 2)
  {s with pc := 13, registers := Function.update re 6 (s.registers 0 * s.registers 3 + s.registers 1 * s.registers 2)}

theorem fields_execute (s : MachineState) (hpc : s.pc = 7) :
    execute scalarProductProgram 6 s = some (fields s) := by
  simp [execute, step, scalarProductProgram, hpc, fields]

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update s.indices 3 (s.indices 18 + 1)
    memory := Function.update (Function.update s.memory (s.indices 18) (s.registers 4))
      (s.indices 18 + 1) (s.registers 6)}

theorem stored_execute (s : MachineState) (hpc : s.pc = 13) (hOne : s.indices 1 = 1) :
    execute scalarProductProgram 3 s = some (stored s) := by
  simp [execute, step, scalarProductProgram, hpc, hOne, stored]

def productResult (s : MachineState) : MachineState :=
  let a := complexWord s.memory (s.indices 16)
  let b := complexWord s.memory (s.indices 17)
  let re := Function.update s.registers 0 a.re
  let re := Function.update re 1 a.im
  let re := Function.update re 2 b.re
  let re := Function.update re 3 b.im
  let re := Function.update re 4 (a.re * b.re)
  let re := Function.update re 5 (a.im * b.im)
  let re := Function.update re 4 (a.re * b.re - a.im * b.im)
  let re := Function.update re 6 (a.re * b.im)
  let re := Function.update re 7 (a.im * b.re)
  let re := Function.update re 6 (a.re * b.im + a.im * b.re)
  {s with
    pc := 16
    indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 18 + 1)
    registers := re
    memory := Function.update (Function.update s.memory (s.indices 18) (a * b).re)
      (s.indices 18 + 1) (a * b).im}

theorem productResult_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scalarProductProgram 16 s = some (productResult s) := by
  have hLoad := loaded_execute s hpc
  have hFields := fields_execute (loaded s) rfl
  have hStore := stored_execute (fields (loaded s)) rfl (by simp [fields, loaded])
  rw [show 16 = 7 + (6 + 3) by decide, execute_add, hLoad, Option.bind_some,
    execute_add, hFields, Option.bind_some]
  simpa [stored, fields, loaded, productResult, complexWord, Complex.mul_re, Complex.mul_im] using hStore

/-- All input loads precede both output stores, so the product identity even
allows overlapping operands/output; outside-word preservation is explicit. -/
theorem scalarProductProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute scalarProductProgram 16 initial = some final ∧ Halted scalarProductProgram final ∧
      final.pc = 16 ∧ complexWord final.memory (initial.indices 18) =
        complexWord initial.memory (initial.indices 16) * complexWord initial.memory (initial.indices 17) ∧
      (∀ a, a ≠ initial.indices 18 → a ≠ initial.indices 18 + 1 → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  refine ⟨productResult initial, productResult_execute initial hpc, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;>
      simp [productResult, complexWord, Function.update_of_ne (by omega : initial.indices 18 ≠ initial.indices 18 + 1)]
  · intro a h0 h1
    simp [productResult, Function.update_of_ne h0, Function.update_of_ne h1]
  · intro i h1 h3
    simp [productResult, h1, h3]
  · intro i hi
    simp [productResult, Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 2),
      Function.update_of_ne (by omega : i ≠ 3), Function.update_of_ne (by omega : i ≠ 4),
      Function.update_of_ne (by omega : i ≠ 5), Function.update_of_ne (by omega : i ≠ 6),
      Function.update_of_ne (by omega : i ≠ 7)]

theorem scalarProductProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before scalarProductProgram after stop) 16 initial = some final ∧
      (embedProgram before scalarProductProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 16 ∧ complexWord final.memory (initial.indices 18) =
        complexWord initial.memory (initial.indices 16) * complexWord initial.memory (initial.indices 17) ∧
      (∀ a, a ≠ initial.indices 18 → a ≠ initial.indices 18 + 1 → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, hz, hm, hi, hr⟩ := scalarProductProgram_correct start rfl
  have hStart : relocateState before.length start = initial := by
    cases initial
    simp_all only [start, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, hz, hm, hi, hr⟩
  · have h := embedProgram_execute before scalarProductProgram after stop 16 start result he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before scalarProductProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLAComplexScalarProduct
