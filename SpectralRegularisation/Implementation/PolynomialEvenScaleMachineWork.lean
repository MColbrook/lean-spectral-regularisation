module

/- Even-coefficient contraction with an ordinary real scaling register.
   The load/store and counted-loop pattern is adapted from the attributed,
   independently reviewed derivative and antipodal coefficient machines. -/
public import SpectralRegularisation.Implementation.PolynomialAntipodalMachineWork

@[expose] public section

noncomputable section
namespace NLAPolynomialEvenScaleMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def evenScaleProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 4 3,
  .indexLiteral 4 2 4,.indexAdd 5 15 1 5,.indexAdd 6 16 1 6,
  .indexBranchLT 1 0 7 18,
  .read 0 5 8,.indexAdd 7 5 2 9,.read 1 7 10,
  .mul 0 0 32 11,.mul 1 1 32 12,
  .write 6 0 13,.indexAdd 7 6 2 14,.write 7 1 15,
  .indexAdd 5 5 3 16,.indexAdd 6 6 4 17,
  .indexAdd 1 1 2 6,.halt]

def ready (s : MachineState) : MachineState :=
  let ix := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 4
  let ix := Function.update (Function.update (Function.update ix 4 2) 5 (s.indices 15)) 6 (s.indices 16)
  {s with pc := 6,indices := ix}

def inputCoefficient (s : MachineState) : ℂ := ⟨s.memory (s.indices 5),s.memory (s.indices 5+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with pc := 10,indices := Function.update s.indices 7 (s.indices 5+1)
          registers := Function.update (Function.update s.registers 0 (inputCoefficient s).re) 1 (inputCoefficient s).im}

def fields (s : MachineState) : MachineState :=
  {s with pc := 12,registers := Function.update (Function.update s.registers 0
    (s.registers 0*s.registers 32)) 1 (s.registers 1*s.registers 32)}

def stored (s : MachineState) : MachineState :=
  {s with pc := 15,indices := Function.update s.indices 7 (s.indices 6+1)
          memory := Function.update (Function.update s.memory (s.indices 6) (s.registers 0))
            (s.indices 6+1) (s.registers 1)}

def advanced (s : MachineState) : MachineState :=
  {s with pc := 17,indices := Function.update (Function.update s.indices 5 (s.indices 5+4)) 6 (s.indices 6+2)}

def bodyResult (s : MachineState) : MachineState := advanced (stored (fields (loaded s)))

theorem evenScaleProgram_length : evenScaleProgram.length = 19 := rfl
theorem guard_fetch : evenScaleProgram[6]? = some (.indexBranchLT 1 0 7 18) := rfl
theorem increment_fetch : evenScaleProgram[17]? = some (.indexAdd 1 1 2 6) := rfl
theorem halt_fetch : evenScaleProgram[18]? = some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute evenScaleProgram 6 s = some (ready s) := by
  simp [execute,step,evenScaleProgram,ready,hpc]

theorem load_execute (s : MachineState) (hpc : s.pc = 7) (hOne : s.indices 2 = 1) :
    execute evenScaleProgram 3 s = some (loaded s) := by
  simp [execute,step,evenScaleProgram,loaded,inputCoefficient,hpc,hOne]

theorem fields_execute (s : MachineState) (hpc : s.pc = 10) :
    execute evenScaleProgram 2 s = some (fields s) := by
  simp [execute,step,evenScaleProgram,fields,hpc]

theorem store_execute (s : MachineState) (hpc : s.pc = 12) (hOne : s.indices 2 = 1) :
    execute evenScaleProgram 3 s = some (stored s) := by
  simp [execute,step,evenScaleProgram,stored,hpc,hOne]

theorem advance_execute (s : MachineState) (hpc : s.pc = 15)
    (hFour : s.indices 3 = 4) (hTwo : s.indices 4 = 2) :
    execute evenScaleProgram 2 s = some (advanced s) := by
  simp [execute,step,evenScaleProgram,advanced,hpc,hFour,hTwo]

theorem body_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 2 = 1) (hFour : s.indices 3 = 4) (hTwo : s.indices 4 = 2) :
    execute evenScaleProgram 10 s = some (bodyResult s) := by
  have hLoad := load_execute s hpc hOne
  have hFields := fields_execute (loaded s) rfl
  have hStore := store_execute (fields (loaded s)) rfl (by simpa [fields,loaded] using hOne)
  have hAdvance := advance_execute (stored (fields (loaded s))) rfl
    (by simpa [stored,fields,loaded] using hFour) (by simpa [stored,fields,loaded] using hTwo)
  rw [show 10 = 3+(2+(3+2)) by decide,execute_add,hLoad,Option.bind_some,
    execute_add,hFields,Option.bind_some,execute_add,hStore,Option.bind_some]
  exact hAdvance

theorem body_value (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 6) 0 = inputCoefficient s*(s.registers 32 : ℂ) := by
  apply Complex.ext <;>
    simp [readComplex,bodyResult,advanced,stored,fields,loaded,inputCoefficient,Complex.mul_re,Complex.mul_im]

theorem body_memory (s : MachineState) :
    ∀ x, x < s.indices 6 ∨ s.indices 6+2 ≤ x → (bodyResult s).memory x = s.memory x := by
  intro x hx
  simp [bodyResult,advanced,stored,fields,loaded,Function.update_of_ne (by omega : x ≠ s.indices 6),
    Function.update_of_ne (by omega : x ≠ s.indices 6+1)]

theorem body_indices (s : MachineState) :
    ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → (bodyResult s).indices r = s.indices r := by
  intro r h5 h6 h7
  simp [bodyResult,advanced,stored,fields,loaded,Function.update_of_ne h5,Function.update_of_ne h6,
    Function.update_of_ne h7]

theorem body_registers (s : MachineState) :
    ∀ r, 2 ≤ r → (bodyResult s).registers r = s.registers r := by
  intro r hr
  simp [bodyResult,advanced,stored,fields,loaded,Function.update_of_ne (by omega : r ≠ 0),
    Function.update_of_ne (by omega : r ≠ 1)]

end NLAPolynomialEvenScaleMachine
end
