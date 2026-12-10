module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAComplexProductMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def productProgram : Program := [
  .indexLiteral 1 1 1,.read 0 15 2,.indexAdd 2 15 1 3,.read 1 2 4,
  .read 2 16 5,.indexAdd 3 16 1 6,.read 3 3 7,
  .mul 4 0 2 8,.mul 5 1 3 9,.sub 5 4 5 10,
  .mul 6 0 3 11,.mul 7 1 2 12,.add 6 6 7 13,
  .write 17 5 14,.indexAdd 2 17 1 15,.write 2 6 16,.halt]

def leftValue (s : MachineState) : ℂ := readComplex s.memory (s.indices 15) 0
def rightValue (s : MachineState) : ℂ := readComplex s.memory (s.indices 16) 0

def loaded (s : MachineState) : MachineState :=
  let a := leftValue s
  let b := rightValue s
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update s.indices 1 1)
      2 (s.indices 15+1)) 3 (s.indices 16+1)
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      0 a.re) 1 a.im) 2 b.re) 3 b.im}

def fields (s : MachineState) : MachineState :=
  let x := s.registers 0*s.registers 2-s.registers 1*s.registers 3
  let y := s.registers 0*s.registers 3+s.registers 1*s.registers 2
  {s with
    pc := 13
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      4 (s.registers 0*s.registers 2)) 5 x) 6 y) 7 (s.registers 1*s.registers 2)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update s.indices 2 (s.indices 17+1)
    memory := Function.update (Function.update s.memory (s.indices 17) (s.registers 5))
      (s.indices 17+1) (s.registers 6)}

def productResult (s : MachineState) : MachineState := stored (fields (loaded s))

theorem productProgram_length : productProgram.length = 17 := rfl
theorem halt_fetch : productProgram[16]? = some .halt := rfl

theorem load_execute (s : MachineState) (hpc : s.pc = 0) :
    execute productProgram 7 s = some (loaded s) := by
  simp [execute,step,productProgram,loaded,leftValue,rightValue,readComplex,hpc]

theorem fields_execute (s : MachineState) (hpc : s.pc = 7) :
    execute productProgram 6 s = some (fields s) := by
  simp [execute,step,productProgram,fields,hpc]
  funext r
  by_cases h4 : r=4 <;> by_cases h5 : r=5 <;> by_cases h6 : r=6 <;> by_cases h7 : r=7 <;> simp_all

theorem store_execute (s : MachineState) (hpc : s.pc = 13) (hOne : s.indices 1 = 1) :
    execute productProgram 3 s = some (stored s) := by
  simp [execute,step,productProgram,stored,hpc,hOne]

theorem result_execute (s : MachineState) (hpc : s.pc = 0) :
    execute productProgram 16 s = some (productResult s) := by
  have hf := fields_execute (loaded s) rfl
  have hs := store_execute (fields (loaded s)) rfl (by simp [fields,loaded])
  rw [show 16=7+(6+3) by decide,execute_add,load_execute s hpc,Option.bind_some,
    execute_add,hf,Option.bind_some]
  exact hs

theorem result_value (s : MachineState) :
    readComplex (productResult s).memory (s.indices 17) 0 = leftValue s * rightValue s := by
  apply Complex.ext <;>
    simp [productResult,stored,fields,loaded,leftValue,rightValue,readComplex,
      Complex.mul_re,Complex.mul_im]

theorem result_memory (s : MachineState) :
    ∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x →
      (productResult s).memory x = s.memory x := by
  intro x hx
  simp [productResult,stored,fields,loaded,Function.update_of_ne (by omega : x ≠ s.indices 17),
    Function.update_of_ne (by omega : x ≠ s.indices 17+1)]

theorem result_indices (s : MachineState) :
    ∀ r, 4 ≤ r → (productResult s).indices r = s.indices r := by
  intro r hr
  simp [productResult,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 1),
    Function.update_of_ne (by omega : r ≠ 2),Function.update_of_ne (by omega : r ≠ 3)]

theorem result_registers (s : MachineState) :
    ∀ r, 8 ≤ r → (productResult s).registers r = s.registers r := by
  intro r hr
  simp [productResult,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
    Function.update_of_ne (by omega : r ≠ 3),Function.update_of_ne (by omega : r ≠ 4),
    Function.update_of_ne (by omega : r ≠ 5),Function.update_of_ne (by omega : r ≠ 6),
    Function.update_of_ne (by omega : r ≠ 7)]

theorem productProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    ∃ final, execute productProgram 16 s = some final ∧ Halted productProgram final ∧
      final.pc = 16 ∧ readComplex final.memory (s.indices 17) 0 = leftValue s * rightValue s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) :=
  ⟨productResult s,result_execute s hpc,halt_fetch,rfl,result_value s,
    result_memory s,result_indices s,result_registers s⟩

theorem productProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) :
    ∃ final, execute (embedProgram before productProgram after stop) 16 s = some final ∧
      (embedProgram before productProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+16 ∧
      readComplex final.memory (s.indices 17) 0 = leftValue s * rightValue s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨final,he,hh,hp,hw,hm,hi,hr⟩ := productProgram_correct initial rfl
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before productProgram after stop 16 initial final he
  rw [hStart] at hTrace
  exact ⟨relocateState before.length final,hTrace,
    embedProgram_halt_target before productProgram after stop final hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLAComplexProductMachine
