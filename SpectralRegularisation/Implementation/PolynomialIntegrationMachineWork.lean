module

/- Ordinary prefix integration: the constant coefficient is actually stored
   as zero and each positive denominator is obtained by indexToReal. Setup
   and scalar body traces here; the complete counted loop is separate. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAPolynomialIntegrationMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def integrationProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,.indexLiteral 6 0 4,
  .literal 0 0 5,.indexAdd 4 15 6 6,.indexAdd 5 16 6 7,
  .write 5 0 8,.indexAdd 5 5 2 9,.write 5 0 10,.indexAdd 5 5 2 11,
  .indexBranchLT 1 0 12 25,
  .read 0 4 13,.indexAdd 4 4 2 14,.read 1 4 15,.indexAdd 4 4 2 16,
  .indexAdd 6 1 2 17,.indexToReal 2 6 18,.div 0 0 2 19,.div 1 1 2 20,
  .write 5 0 21,.indexAdd 5 5 2 22,.write 5 1 23,.indexAdd 5 5 2 24,
  .indexAdd 1 1 2 11,.indexAdd 0 0 2 26,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 11
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 0) 2 1) 3 2) 6 0) 4 (s.indices 15)) 5 (s.indices 16+2)
    registers := Function.update s.registers 0 0
    memory := Function.update (Function.update s.memory (s.indices 16) 0) (s.indices 16+1) 0}

def inputCoefficient (s : MachineState) : ℂ := ⟨s.memory (s.indices 4),s.memory (s.indices 4+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update s.indices 4 (s.indices 4+2)
    registers := Function.update (Function.update s.registers 0 (inputCoefficient s).re) 1 (inputCoefficient s).im}

def fields (s : MachineState) : MachineState :=
  let d : ℝ := ((s.indices 1+1:ℕ):ℝ)
  let r := Function.update s.registers 2 d
  let r := Function.update r 0 (s.registers 0/d)
  {s with
    pc := 20
    indices := Function.update s.indices 6 (s.indices 1+1)
    registers := Function.update r 1 (s.registers 1/d)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 24
    indices := Function.update s.indices 5 (s.indices 5+2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0)) (s.indices 5+1) (s.registers 1)}

def bodyResult (s : MachineState) : MachineState := stored (fields (loaded s))
def converted (s : MachineState) : MachineState :=
  {s with
    pc := 26
    indices := Function.update s.indices 0 (s.indices 0+s.indices 2)}

theorem integrationProgram_length : integrationProgram.length=27 := rfl
theorem guard_fetch : integrationProgram[11]?=some (.indexBranchLT 1 0 12 25) := rfl
theorem increment_fetch : integrationProgram[24]?=some (.indexAdd 1 1 2 11) := rfl
theorem count_fetch : integrationProgram[25]?=some (.indexAdd 0 0 2 26) := rfl
theorem halt_fetch : integrationProgram[26]?=some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute integrationProgram 11 s=some (ready s) := by
  simp [execute,step,integrationProgram,ready,hpc]

theorem setup_zero (s : MachineState) : readComplex (ready s).memory (s.indices 16) 0=0 := by
  apply Complex.ext <;> simp [ready,readComplex]

theorem setup_memory (s : MachineState) :
    ∀ z, z<s.indices 16 ∨ s.indices 16+2≤z → (ready s).memory z=s.memory z := by
  intro z hz
  simp [ready,Function.update_of_ne (by omega : z≠s.indices 16),
    Function.update_of_ne (by omega : z≠s.indices 16+1)]

theorem load_execute (s : MachineState) (hpc : s.pc=12) (hOne : s.indices 2=1) :
    execute integrationProgram 4 s=some (loaded s) := by
  simp [execute,step,integrationProgram,loaded,inputCoefficient,hpc,hOne]

theorem fields_execute (s : MachineState) (hpc : s.pc=16) (hOne : s.indices 2=1) :
    execute integrationProgram 4 s=some (fields s) := by
  have hNe : (s.indices 1:ℝ)+1≠0 := by positivity
  simp [execute,step,integrationProgram,fields,hpc,hOne,hNe]

theorem store_execute (s : MachineState) (hpc : s.pc=20) (hOne : s.indices 2=1) :
    execute integrationProgram 4 s=some (stored s) := by
  simp [execute,step,integrationProgram,stored,hpc,hOne]

theorem body_execute (s : MachineState) (hpc : s.pc=12) (hOne : s.indices 2=1) :
    execute integrationProgram 12 s=some (bodyResult s) := by
  have hLoad := load_execute s hpc hOne
  have hFields := fields_execute (loaded s) rfl (by simpa [loaded] using hOne)
  have hStore := store_execute (fields (loaded s)) rfl (by simpa [fields,loaded] using hOne)
  rw [show 12=4+(4+4) by decide,execute_add,hLoad,Option.bind_some,execute_add,hFields,Option.bind_some]
  exact hStore

theorem body_value (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 5) 0=inputCoefficient s/((s.indices 1+1:ℕ):ℂ) := by
  have hNe : (s.indices 1:ℝ)+1≠0 := by positivity
  apply Complex.ext <;>
    simp [readComplex,bodyResult,stored,fields,loaded,inputCoefficient,
      Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
    field_simp [hNe] <;> ring

theorem body_memory (s : MachineState) :
    ∀ z, z<s.indices 5 ∨ s.indices 5+2≤z → (bodyResult s).memory z=s.memory z := by
  intro z hz
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne (by omega : z≠s.indices 5),
    Function.update_of_ne (by omega : z≠s.indices 5+1)]

theorem body_indices (s : MachineState) :
    ∀ r, r≠4 → r≠5 → r≠6 → (bodyResult s).indices r=s.indices r := by
  intro r h4 h5 h6
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne h4,Function.update_of_ne h5,Function.update_of_ne h6]

theorem body_registers (s : MachineState) :
    ∀ r, 3≤r → (bodyResult s).registers r=s.registers r := by
  intro r hr
  simp [bodyResult,stored,fields,loaded,Function.update_of_ne (by omega : r≠0),
    Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠2)]

theorem count_execute (s : MachineState) (hpc : s.pc=25) :
    execute integrationProgram 1 s=some (converted s) := by
  simp [execute,step,integrationProgram,converted,hpc]

end NLAPolynomialIntegrationMachine
