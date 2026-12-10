module

/- Actual ordinary-word complex quotient used for interpolation weights.
   All four input words are read before either output write. Both field divisions
   have a denominator derived nonzero from the actual loaded complex divisor. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAComplexQuotientMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def quotientProgram : Program := [
  .indexLiteral 1 1 1,.read 0 15 2,.indexAdd 2 15 1 3,.read 1 2 4,
  .read 2 16 5,.indexAdd 3 16 1 6,.read 3 3 7,
  .mul 4 2 2 8,.mul 5 3 3 9,.add 4 4 5 10,
  .mul 5 0 2 11,.mul 6 1 3 12,.add 5 5 6 13,
  .mul 6 1 2 14,.mul 7 0 3 15,.sub 6 6 7 16,
  .div 5 5 4 17,.div 6 6 4 18,
  .write 17 5 19,.indexAdd 2 17 1 20,.write 2 6 21,.halt]

def numerator (s : MachineState) : ℂ := readComplex s.memory (s.indices 15) 0
def denominator (s : MachineState) : ℂ := readComplex s.memory (s.indices 16) 0

def loaded (s : MachineState) : MachineState :=
  let a := numerator s
  let b := denominator s
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update s.indices 1 1)
      2 (s.indices 15+1)) 3 (s.indices 16+1)
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      0 a.re) 1 a.im) 2 b.re) 3 b.im}

def fields (s : MachineState) : MachineState :=
  let d := s.registers 2*s.registers 2+s.registers 3*s.registers 3
  let x := (s.registers 0*s.registers 2+s.registers 1*s.registers 3)/d
  let y := (s.registers 1*s.registers 2-s.registers 0*s.registers 3)/d
  {s with
    pc := 18
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      4 d) 5 x) 6 y) 7 (s.registers 0*s.registers 3)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 21
    indices := Function.update s.indices 2 (s.indices 17+1)
    memory := Function.update (Function.update s.memory (s.indices 17) (s.registers 5))
      (s.indices 17+1) (s.registers 6)}

def quotientResult (s : MachineState) : MachineState := stored (fields (loaded s))

theorem quotientProgram_length : quotientProgram.length = 22 := rfl
theorem halt_fetch : quotientProgram[21]? = some .halt := rfl

theorem load_execute (s : MachineState) (hpc : s.pc = 0) :
    execute quotientProgram 7 s = some (loaded s) := by
  simp [execute,step,quotientProgram,loaded,numerator,denominator,readComplex,hpc]

theorem fields_execute (s : MachineState) (hpc : s.pc = 7)
    (hd : s.registers 2*s.registers 2+s.registers 3*s.registers 3 ≠ 0) :
    execute quotientProgram 11 s = some (fields s) := by
  simp [execute,step,quotientProgram,fields,hpc,hd]
  funext r
  by_cases h4 : r=4 <;> by_cases h5 : r=5 <;> by_cases h6 : r=6 <;> by_cases h7 : r=7 <;> simp_all

theorem store_execute (s : MachineState) (hpc : s.pc = 18) (hOne : s.indices 1 = 1) :
    execute quotientProgram 3 s = some (stored s) := by
  simp [execute,step,quotientProgram,stored,hpc,hOne]

theorem squared_denominator_ne_zero (z : ℂ) (hz : z ≠ 0) :
    z.re*z.re+z.im*z.im ≠ 0 := by
  intro h
  have hr : z.re=0 := by nlinarith only [sq_nonneg z.re,sq_nonneg z.im,h]
  have hi : z.im=0 := by nlinarith only [sq_nonneg z.re,sq_nonneg z.im,h]
  exact hz (Complex.ext hr hi)

theorem result_execute (s : MachineState) (hpc : s.pc = 0) (hDen : denominator s ≠ 0) :
    execute quotientProgram 21 s = some (quotientResult s) := by
  have hd := squared_denominator_ne_zero (denominator s) hDen
  have hf := fields_execute (loaded s) rfl (by simpa [loaded] using hd)
  have hs := store_execute (fields (loaded s)) rfl (by simp [fields,loaded])
  rw [show 21=7+(11+3) by decide,execute_add,load_execute s hpc,Option.bind_some,
    execute_add,hf,Option.bind_some]
  exact hs

theorem result_value (s : MachineState) :
    readComplex (quotientResult s).memory (s.indices 17) 0 = numerator s / denominator s := by
  apply Complex.ext <;>
    simp [quotientResult,stored,fields,loaded,numerator,denominator,readComplex,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,add_div,sub_div]

theorem result_memory (s : MachineState) :
    ∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x →
      (quotientResult s).memory x = s.memory x := by
  intro x hx
  simp [quotientResult,stored,fields,loaded,Function.update_of_ne (by omega : x ≠ s.indices 17),
    Function.update_of_ne (by omega : x ≠ s.indices 17+1)]

theorem result_indices (s : MachineState) :
    ∀ r, 4 ≤ r → (quotientResult s).indices r = s.indices r := by
  intro r hr
  simp [quotientResult,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 1),
    Function.update_of_ne (by omega : r ≠ 2),Function.update_of_ne (by omega : r ≠ 3)]

theorem result_registers (s : MachineState) :
    ∀ r, 8 ≤ r → (quotientResult s).registers r = s.registers r := by
  intro r hr
  simp [quotientResult,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
    Function.update_of_ne (by omega : r ≠ 3),Function.update_of_ne (by omega : r ≠ 4),
    Function.update_of_ne (by omega : r ≠ 5),Function.update_of_ne (by omega : r ≠ 6),
    Function.update_of_ne (by omega : r ≠ 7)]

theorem quotientProgram_correct (s : MachineState) (hpc : s.pc = 0) (hDen : denominator s ≠ 0) :
    ∃ final, execute quotientProgram 21 s = some final ∧ Halted quotientProgram final ∧
      final.pc = 21 ∧ readComplex final.memory (s.indices 17) 0 = numerator s / denominator s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) :=
  ⟨quotientResult s,result_execute s hpc hDen,halt_fetch,rfl,result_value s,
    result_memory s,result_indices s,result_registers s⟩

theorem quotientProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) (hDen : denominator s ≠ 0) :
    ∃ final, execute (embedProgram before quotientProgram after stop) 21 s = some final ∧
      (embedProgram before quotientProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+21 ∧
      readComplex final.memory (s.indices 17) 0 = numerator s / denominator s ∧
      (∀ x, x < s.indices 17 ∨ s.indices 17+2 ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨final,he,hh,hp,hw,hm,hi,hr⟩ := quotientProgram_correct initial rfl hDen
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before quotientProgram after stop 21 initial final he
  rw [hStart] at hTrace
  exact ⟨relocateState before.length final,hTrace,
    embedProgram_halt_target before quotientProgram after stop final hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLAComplexQuotientMachine
