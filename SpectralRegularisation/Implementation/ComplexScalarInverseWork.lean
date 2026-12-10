module

public import SpectralRegularisation

@[expose] public section

noncomputable section
namespace NLAComplexScalarInverse
open DeterministicSpectralRegularisation

def complexWord (memory : ℕ → ℝ) (base : ℕ) : ℂ :=
  ⟨memory base,memory (base+1)⟩

/-- Actual ordinary-memory division leaf. All input loads precede both stores. -/
def scalarInverseProgram : Program := [
  .indexLiteral 1 1 1,
  .read 0 16 2,
  .indexAdd 3 16 1 3,
  .read 1 3 4,
  .mul 2 0 0 5,
  .mul 3 1 1 6,
  .add 2 2 3 7,
  .div 3 0 2 8,
  .literal 4 0 9,
  .sub 4 4 1 10,
  .div 4 4 2 11,
  .write 17 3 12,
  .indexAdd 3 17 1 13,
  .write 3 4 14,
  .halt]

theorem scalarInverseProgram_length : scalarInverseProgram.length = 15 := rfl

def loaded (s : MachineState) : MachineState :=
  let z := complexWord s.memory (s.indices 16)
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 16+1)
    registers := Function.update (Function.update s.registers 0 z.re) 1 z.im}

theorem loaded_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scalarInverseProgram 4 s = some (loaded s) := by
  simp [execute,step,scalarInverseProgram,hpc,loaded,complexWord]

def fields (s : MachineState) : MachineState :=
  let d := s.registers 0*s.registers 0+s.registers 1*s.registers 1
  {s with
    pc := 11
    registers := Function.update (Function.update (Function.update s.registers 2 d)
      3 (s.registers 0/d)) 4 (-s.registers 1/d)}

theorem fields_execute (s : MachineState) (hpc : s.pc = 4)
    (hd : s.registers 0*s.registers 0+s.registers 1*s.registers 1 ≠ 0) :
    execute scalarInverseProgram 7 s = some (fields s) := by
  simp [execute,step,scalarInverseProgram,hpc,fields,hd]
  funext r
  by_cases h2 : r = 2 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> simp_all

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 14
    indices := Function.update s.indices 3 (s.indices 17+1)
    memory := Function.update (Function.update s.memory (s.indices 17) (s.registers 3))
      (s.indices 17+1) (s.registers 4)}

theorem stored_execute (s : MachineState) (hpc : s.pc = 11) (hOne : s.indices 1 = 1) :
    execute scalarInverseProgram 3 s = some (stored s) := by
  simp [execute,step,scalarInverseProgram,hpc,hOne,stored]

theorem denominator_ne_zero (z : ℂ) (hz : z ≠ 0) : z.re*z.re+z.im*z.im ≠ 0 := by
  intro h
  have hr : z.re = 0 := by nlinarith only [sq_nonneg z.re,sq_nonneg z.im,h]
  have hi : z.im = 0 := by nlinarith only [sq_nonneg z.re,sq_nonneg z.im,h]
  apply hz
  exact Complex.ext hr hi

def inverseResult (s : MachineState) : MachineState := stored (fields (loaded s))

theorem inverseResult_execute (s : MachineState) (hpc : s.pc = 0)
    (hz : complexWord s.memory (s.indices 16) ≠ 0) :
    execute scalarInverseProgram 14 s = some (inverseResult s) := by
  have hd := denominator_ne_zero (complexWord s.memory (s.indices 16)) hz
  have hFields := fields_execute (loaded s) rfl (by simpa [loaded] using hd)
  have hStored := stored_execute (fields (loaded s)) rfl (by simp [fields,loaded])
  rw [show 14 = 4+(7+3) by decide,execute_add,loaded_execute s hpc,Option.bind_some,
    execute_add,hFields,Option.bind_some]
  exact hStored

/-- Both guarded divisions have nonzero denominator from the actual loaded
complex word. Aliasing input/output is allowed; all other words are framed. -/
theorem scalarInverseProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hz : complexWord s.memory (s.indices 16) ≠ 0) :
    ∃ final, execute scalarInverseProgram 14 s = some final ∧ Halted scalarInverseProgram final ∧
      final.pc = 14 ∧ complexWord final.memory (s.indices 17) = (complexWord s.memory (s.indices 16))⁻¹ ∧
      (∀ a, a ≠ s.indices 17 → a ≠ s.indices 17+1 → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = s.registers i) := by
  refine ⟨inverseResult s,inverseResult_execute s hpc hz,rfl,rfl,?_,?_,?_,?_⟩
  · apply Complex.ext <;>
      simp [inverseResult,stored,fields,loaded,complexWord,Complex.inv_re,Complex.inv_im,
        Complex.normSq_apply]
  · intro a h0 h1
    simp [inverseResult,stored,fields,loaded,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro i h1 h3
    simp [inverseResult,stored,fields,loaded,h1,h3]
  · intro i hi
    simp [inverseResult,stored,fields,loaded,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 1),Function.update_of_ne (by omega : i ≠ 2),
      Function.update_of_ne (by omega : i ≠ 3),Function.update_of_ne (by omega : i ≠ 4)]

theorem scalarInverseProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length)
    (hz : complexWord s.memory (s.indices 16) ≠ 0) :
    ∃ final, execute (embedProgram before scalarInverseProgram after stop) 14 s = some final ∧
      (embedProgram before scalarInverseProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+14 ∧
      complexWord final.memory (s.indices 17) = (complexWord s.memory (s.indices 16))⁻¹ ∧
      (∀ a, a ≠ s.indices 17 → a ≠ s.indices 17+1 → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨result,he,hh,hp,hw,hm,hi,hr⟩ := scalarInverseProgram_correct source rfl hz
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before scalarInverseProgram after stop 14 source result he
  rw [hStart] at hTrace
  exact ⟨relocateState before.length result,hTrace,
    embedProgram_halt_target before scalarInverseProgram after stop result hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLAComplexScalarInverse
