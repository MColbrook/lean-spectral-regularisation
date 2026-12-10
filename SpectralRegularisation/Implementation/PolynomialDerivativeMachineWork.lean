module

/- Ordinary ascending coefficient differentiation. Each integer coefficient
   multiplier is obtained by an actual charged indexToReal instruction. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAPolynomialDerivativeMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

def derivativeProgram : Program := [
  .indexLiteral 1 1 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,.indexLiteral 6 0 4,
  .indexAdd 4 15 3 5,.indexAdd 5 16 6 6,
  .indexBranchLT 1 0 7 19,
  .read 0 4 8,.indexAdd 4 4 2 9,.read 1 4 10,.indexAdd 4 4 2 11,
  .indexToReal 2 1 12,.mul 0 0 2 13,.mul 1 1 2 14,
  .write 5 0 15,.indexAdd 5 5 2 16,.write 5 1 17,.indexAdd 5 5 2 18,
  .indexAdd 1 1 2 6,.indexSub 0 0 2 20,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 1) 2 1) 3 2) 6 0)
      4 (s.indices 15+2)) 5 (s.indices 16)}

def inputCoefficient (s : MachineState) : ℂ :=
  ⟨s.memory (s.indices 4),s.memory (s.indices 4+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 11
    indices := Function.update s.indices 4 (s.indices 4+2)
    registers := Function.update (Function.update s.registers 0 (inputCoefficient s).re) 1 (inputCoefficient s).im}

def fields (s : MachineState) : MachineState :=
  let r := Function.update s.registers 2 (s.indices 1 : ℝ)
  let r := Function.update r 0 (s.registers 0*(s.indices 1 : ℝ))
  {s with pc := 14,registers := Function.update r 1 (s.registers 1*(s.indices 1 : ℝ))}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 18
    indices := Function.update s.indices 5 (s.indices 5+2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0))
      (s.indices 5+1) (s.registers 1)}

def bodyResult (s : MachineState) : MachineState := stored (fields (loaded s))

def converted (s : MachineState) : MachineState :=
  {s with pc := 20,indices := Function.update s.indices 0 (s.indices 0-s.indices 2)}

theorem derivativeProgram_length : derivativeProgram.length = 21 := rfl
theorem guard_fetch : derivativeProgram[6]? = some (.indexBranchLT 1 0 7 19) := rfl
theorem increment_fetch : derivativeProgram[18]? = some (.indexAdd 1 1 2 6) := rfl
theorem count_fetch : derivativeProgram[19]? = some (.indexSub 0 0 2 20) := rfl
theorem halt_fetch : derivativeProgram[20]? = some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute derivativeProgram 6 s = some (ready s) := by
  simp [execute,step,derivativeProgram,ready,hpc]

theorem load_execute (s : MachineState) (hpc : s.pc = 7) (hOne : s.indices 2 = 1) :
    execute derivativeProgram 4 s = some (loaded s) := by
  simp [execute,step,derivativeProgram,loaded,inputCoefficient,hpc,hOne]

theorem fields_execute (s : MachineState) (hpc : s.pc = 11) :
    execute derivativeProgram 3 s = some (fields s) := by
  simp [execute,step,derivativeProgram,fields,hpc]

theorem store_execute (s : MachineState) (hpc : s.pc = 14) (hOne : s.indices 2 = 1) :
    execute derivativeProgram 4 s = some (stored s) := by
  simp [execute,step,derivativeProgram,stored,hpc,hOne]

theorem body_execute (s : MachineState) (hpc : s.pc = 7) (hOne : s.indices 2 = 1) :
    execute derivativeProgram 11 s = some (bodyResult s) := by
  have hLoad := load_execute s hpc hOne
  have hFields := fields_execute (loaded s) rfl
  have hStore := store_execute (fields (loaded s)) rfl (by simpa [fields,loaded] using hOne)
  rw [show 11 = 4+(3+4) by decide,execute_add,hLoad,Option.bind_some,execute_add,hFields,Option.bind_some]
  exact hStore

theorem body_value (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 5) 0 = inputCoefficient s*(s.indices 1 : ℂ) := by
  apply Complex.ext <;>
    simp [readComplex,bodyResult,stored,fields,loaded,inputCoefficient,Complex.mul_re,Complex.mul_im]

theorem body_memory (s : MachineState) :
    ∀ x, x < s.indices 5 ∨ s.indices 5+2 ≤ x → (bodyResult s).memory x = s.memory x := by
  intro x hx
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne (by omega : x ≠ s.indices 5),
    Function.update_of_ne (by omega : x ≠ s.indices 5+1)]

theorem body_indices (s : MachineState) :
    ∀ r, r ≠ 4 → r ≠ 5 → (bodyResult s).indices r = s.indices r := by
  intro r h4 h5
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne h4,Function.update_of_ne h5]

theorem body_registers (s : MachineState) :
    ∀ r, 3 ≤ r → (bodyResult s).registers r = s.registers r := by
  intro r hr
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2)]

theorem count_execute (s : MachineState) (hpc : s.pc = 19) :
    execute derivativeProgram 1 s = some (converted s) := by
  simp [execute,step,derivativeProgram,converted,hpc]

end NLAPolynomialDerivativeMachine
