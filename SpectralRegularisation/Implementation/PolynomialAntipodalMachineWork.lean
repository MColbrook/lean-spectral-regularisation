module

/- Ordinary coefficient copy with an actually updated alternating sign.
   The load/store proof pattern reuses full_resolvents' independently reviewed
   PolynomialDerivativeMachineWork; this module's new code/proofs are by ROOT. -/
public import SpectralRegularisation.Implementation.PolynomialDerivativeMachineWork

@[expose] public section

noncomputable section
namespace NLAPolynomialAntipodalMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def antipodalProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,
  .indexAdd 4 15 1 4,.indexAdd 5 16 1 5,.literal 0 1 6,.literal 1 (-1) 7,
  .indexBranchLT 1 0 8 20,
  .read 2 4 9,.indexAdd 4 4 2 10,.read 3 4 11,.indexAdd 4 4 2 12,
  .mul 2 2 0 13,.mul 3 3 0 14,
  .write 5 2 15,.indexAdd 5 5 2 16,.write 5 3 17,.indexAdd 5 5 2 18,
  .mul 0 0 1 19,.indexAdd 1 1 2 7,.halt]

def ready (s : MachineState) : MachineState :=
  let ix := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 2
  let ix := Function.update (Function.update ix 4 (s.indices 15)) 5 (s.indices 16)
  {s with pc := 7,indices := ix,registers := Function.update (Function.update s.registers 0 1) 1 (-1)}

def inputCoefficient (s : MachineState) : ℂ := ⟨s.memory (s.indices 4),s.memory (s.indices 4+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 12
    indices := Function.update s.indices 4 (s.indices 4+2)
    registers := Function.update (Function.update s.registers 2 (inputCoefficient s).re) 3 (inputCoefficient s).im}

def fields (s : MachineState) : MachineState :=
  let r := Function.update s.registers 2 (s.registers 2*s.registers 0)
  {s with pc := 14,registers := Function.update r 3 (s.registers 3*s.registers 0)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 18
    indices := Function.update s.indices 5 (s.indices 5+2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 2))
      (s.indices 5+1) (s.registers 3)}

def signed (s : MachineState) : MachineState :=
  {s with pc := 19,registers := Function.update s.registers 0 (s.registers 0*s.registers 1)}

def bodyResult (s : MachineState) : MachineState := signed (stored (fields (loaded s)))

theorem antipodalProgram_length : antipodalProgram.length = 21 := rfl
theorem guard_fetch : antipodalProgram[7]? = some (.indexBranchLT 1 0 8 20) := rfl
theorem increment_fetch : antipodalProgram[19]? = some (.indexAdd 1 1 2 7) := rfl
theorem halt_fetch : antipodalProgram[20]? = some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute antipodalProgram 7 s = some (ready s) := by
  simp [execute,step,antipodalProgram,ready,hpc]

theorem load_execute (s : MachineState) (hpc : s.pc = 8) (hOne : s.indices 2 = 1) :
    execute antipodalProgram 4 s = some (loaded s) := by
  simp [execute,step,antipodalProgram,loaded,inputCoefficient,hpc,hOne]

theorem fields_execute (s : MachineState) (hpc : s.pc = 12) :
    execute antipodalProgram 2 s = some (fields s) := by
  simp [execute,step,antipodalProgram,fields,hpc]

theorem store_execute (s : MachineState) (hpc : s.pc = 14) (hOne : s.indices 2 = 1) :
    execute antipodalProgram 4 s = some (stored s) := by
  simp [execute,step,antipodalProgram,stored,hpc,hOne]

theorem sign_execute (s : MachineState) (hpc : s.pc = 18) :
    execute antipodalProgram 1 s = some (signed s) := by
  simp [execute,step,antipodalProgram,signed,hpc]

theorem body_execute (s : MachineState) (hpc : s.pc = 8) (hOne : s.indices 2 = 1) :
    execute antipodalProgram 11 s = some (bodyResult s) := by
  have hLoad := load_execute s hpc hOne
  have hFields := fields_execute (loaded s) rfl
  have hStore := store_execute (fields (loaded s)) rfl (by simpa [fields,loaded] using hOne)
  have hSign := sign_execute (stored (fields (loaded s))) rfl
  rw [show 11 = 4+(2+(4+1)) by decide,execute_add,hLoad,Option.bind_some,
    execute_add,hFields,Option.bind_some,execute_add,hStore,Option.bind_some]
  exact hSign

theorem body_value (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 5) 0 = inputCoefficient s*(s.registers 0 : ℂ) := by
  apply Complex.ext <;>
    simp [readComplex,bodyResult,signed,stored,fields,loaded,inputCoefficient,Complex.mul_re,Complex.mul_im]

theorem body_sign (s : MachineState) :
    (bodyResult s).registers 0 = s.registers 0*s.registers 1 ∧ (bodyResult s).registers 1 = s.registers 1 := by
  simp [bodyResult,signed,stored,fields,loaded]

theorem body_memory (s : MachineState) :
    ∀ x, x < s.indices 5 ∨ s.indices 5+2 ≤ x → (bodyResult s).memory x = s.memory x := by
  intro x hx
  simp [bodyResult,signed,stored,fields,loaded,Function.update_of_ne (by omega : x ≠ s.indices 5),
    Function.update_of_ne (by omega : x ≠ s.indices 5+1)]

theorem body_indices (s : MachineState) :
    ∀ r, r ≠ 4 → r ≠ 5 → (bodyResult s).indices r = s.indices r := by
  intro r h4 h5
  simp [bodyResult,signed,stored,fields,loaded,Function.update_of_ne h4,Function.update_of_ne h5]

theorem body_registers (s : MachineState) :
    ∀ r, 4 ≤ r → (bodyResult s).registers r = s.registers r := by
  intro r hr
  simp [bodyResult,signed,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
    Function.update_of_ne (by omega : r ≠ 3)]

end NLAPolynomialAntipodalMachine
end
