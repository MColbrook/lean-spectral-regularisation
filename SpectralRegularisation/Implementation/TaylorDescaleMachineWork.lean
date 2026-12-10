module

/- Reverse convolution extraction with actual division by successive
   computed factorials. No factorial table or supplied nonzero oracle. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.TaylorFactorialAlgebraWork

@[expose] public section

noncomputable section
namespace NLATaylorDescaleMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def descaleProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,.indexLiteral 7 0 4,
  .indexSub 8 0 2 5,.indexMul 8 8 3 6,.indexAdd 4 15 8 7,.indexAdd 5 16 7 8,
  .literal 0 1 9,.indexBranchLT 1 0 10 25,
  .read 1 4 11,.indexAdd 4 4 2 12,.read 2 4 13,
  .indexSub 4 4 2 14,.indexSub 4 4 3 15,
  .div 1 1 0 16,.div 2 2 0 17,
  .write 5 1 18,.indexAdd 5 5 2 19,.write 5 2 20,.indexAdd 5 5 2 21,
  .indexAdd 7 1 2 22,.indexToReal 3 7 23,.mul 0 0 3 24,
  .indexAdd 1 1 2 9,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 2) 7 0)
        8 (2*(s.indices 0-1))) 4 (s.indices 15+2*(s.indices 0-1))) 5 (s.indices 16)
    registers := Function.update s.registers 0 1}

def inputCoefficient (s : MachineState) : ℂ := ⟨s.memory (s.indices 4),s.memory (s.indices 4+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 15
    indices := Function.update s.indices 4 (s.indices 4-2)
    registers := Function.update (Function.update s.registers 1 (inputCoefficient s).re) 2 (inputCoefficient s).im}

def divided (s : MachineState) : MachineState :=
  {s with
    pc := 17
    registers := Function.update (Function.update s.registers 1 (s.registers 1/s.registers 0)) 2
      (s.registers 2/s.registers 0)}

def written (s : MachineState) : MachineState :=
  {s with
    pc := 21
    indices := Function.update s.indices 5 (s.indices 5+2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 1))
      (s.indices 5+1) (s.registers 2)}

def updated (s : MachineState) : MachineState :=
  {s with
    pc := 24
    indices := Function.update s.indices 7 (s.indices 1+1)
    registers := Function.update (Function.update s.registers 3 ((s.indices 1+1:ℕ):ℝ)) 0
      (s.registers 0*((s.indices 1+1:ℕ):ℝ))}

def bodyResult (s : MachineState) : MachineState := updated (written (divided (loaded s)))

theorem descaleProgram_length : descaleProgram.length=26 := rfl
theorem guard_fetch : descaleProgram[9]?=some (.indexBranchLT 1 0 10 25) := rfl
theorem increment_fetch : descaleProgram[24]?=some (.indexAdd 1 1 2 9) := rfl
theorem halt_fetch : descaleProgram[25]?=some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute descaleProgram 9 s=some (ready s) := by
  simp [execute,step,descaleProgram,ready,hpc,Nat.mul_comm]

theorem load_execute (s : MachineState) (hpc : s.pc=10)
    (hOne : s.indices 2=1) (hTwo : s.indices 3=2) :
    execute descaleProgram 5 s=some (loaded s) := by
  simp [execute,step,descaleProgram,loaded,inputCoefficient,hpc,hOne,hTwo]

theorem divide_execute (s : MachineState) (hpc : s.pc=15) (hNonzero : s.registers 0≠0) :
    execute descaleProgram 2 s=some (divided s) := by
  simp [execute,step,descaleProgram,divided,hpc,hNonzero]

theorem write_execute (s : MachineState) (hpc : s.pc=17) (hOne : s.indices 2=1) :
    execute descaleProgram 4 s=some (written s) := by
  simp [execute,step,descaleProgram,written,hpc,hOne]

theorem update_execute (s : MachineState) (hpc : s.pc=21) (hOne : s.indices 2=1) :
    execute descaleProgram 3 s=some (updated s) := by
  simp [execute,step,descaleProgram,updated,hpc,hOne]

theorem body_execute (s : MachineState) (hpc : s.pc=10)
    (hOne : s.indices 2=1) (hTwo : s.indices 3=2) (hNonzero : s.registers 0≠0) :
    execute descaleProgram 14 s=some (bodyResult s) := by
  have hL := load_execute s hpc hOne hTwo
  have hD := divide_execute (loaded s) rfl (by simpa [loaded] using hNonzero)
  have hW := write_execute (divided (loaded s)) rfl (by simpa [divided,loaded] using hOne)
  have hU := update_execute (written (divided (loaded s))) rfl (by simpa [written,divided,loaded] using hOne)
  rw [show 14=5+(2+(4+3)) by decide,execute_add,hL,Option.bind_some,
    execute_add,hD,Option.bind_some,execute_add,hW,Option.bind_some]
  exact hU

theorem body_value (s : MachineState) (hNonzero : s.registers 0≠0) :
    readComplex (bodyResult s).memory (s.indices 5) 0=inputCoefficient s/(s.registers 0:ℂ) := by
  apply Complex.ext <;>
    simp [bodyResult,updated,written,divided,loaded,readComplex,inputCoefficient,
      Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> field_simp [hNonzero] <;> ring

theorem body_factorial (s : MachineState) :
    (bodyResult s).registers 0=s.registers 0*((s.indices 1+1:ℕ):ℝ) := by
  simp [bodyResult,updated,written,divided,loaded]

theorem body_memory (s : MachineState) :
    ∀ x, x < s.indices 5 ∨ s.indices 5+2 ≤ x → (bodyResult s).memory x=s.memory x := by
  intro x hx
  simp [bodyResult,updated,written,divided,loaded,
    Function.update_of_ne (by omega : x≠s.indices 5),Function.update_of_ne (by omega : x≠s.indices 5+1)]

theorem body_indices (s : MachineState) :
    ∀ r, r≠4 → r≠5 → r≠7 → (bodyResult s).indices r=s.indices r := by
  intro r h4 h5 h7
  simp [bodyResult,updated,written,divided,loaded,Function.update_of_ne h4,
    Function.update_of_ne h5,Function.update_of_ne h7]

theorem body_registers (s : MachineState) :
    ∀ r, 4 ≤ r → (bodyResult s).registers r=s.registers r := by
  intro r hr
  simp [bodyResult,updated,written,divided,loaded,
    Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
    Function.update_of_ne (by omega : r≠2),Function.update_of_ne (by omega : r≠3)]

end NLATaylorDescaleMachine
end
