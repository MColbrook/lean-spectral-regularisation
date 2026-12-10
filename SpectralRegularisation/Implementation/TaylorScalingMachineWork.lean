module

/- Ordinary coefficient scaling for fast Taylor translation. The factorial
   and exponential coefficient are advanced by executed multiplication and
   division by the charged conversion of the positive counter j+1. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.TaylorFactorialAlgebraWork

@[expose] public section

noncomputable section
namespace NLATaylorScalingMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree

def scalingProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,.indexLiteral 7 0 4,
  .indexAdd 4 15 7 5,.indexSub 8 0 2 6,.indexMul 8 8 3 7,.indexAdd 5 16 8 8,
  .indexAdd 6 17 7 9,.literal 0 1 10,.literal 1 1 11,.literal 2 0 12,
  .indexBranchLT 1 0 13 40,
  .read 3 4 14,.indexAdd 4 4 2 15,.read 4 4 16,.indexAdd 4 4 2 17,
  .mul 3 3 0 18,.mul 4 4 0 19,
  .write 5 3 20,.indexAdd 5 5 2 21,.write 5 4 22,
  .indexSub 5 5 2 23,.indexSub 5 5 3 24,
  .write 6 1 25,.indexAdd 6 6 2 26,.write 6 2 27,.indexAdd 6 6 2 28,
  .indexAdd 7 1 2 29,.indexToReal 7 7 30,
  .mul 5 1 10 31,.mul 6 2 11 32,.sub 5 5 6 33,
  .mul 6 1 11 34,.mul 8 2 10 35,.add 6 6 8 36,
  .div 1 5 7 37,.div 2 6 7 38,.mul 0 0 7 39,
  .indexAdd 1 1 2 12,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 12
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.indices
        1 0) 2 1) 3 2) 7 0) 4 (s.indices 15)) 8 (2*(s.indices 0-1)))
        5 (s.indices 16+2*(s.indices 0-1))) 6 (s.indices 17)
    registers := Function.update (Function.update (Function.update s.registers 0 1) 1 1) 2 0}

def inputCoefficient (s : MachineState) : ℂ := ⟨s.memory (s.indices 4),s.memory (s.indices 4+1)⟩
def currentExponential (s : MachineState) : ℂ := ⟨s.registers 1,s.registers 2⟩
def center (s : MachineState) : ℂ := ⟨s.registers 10,s.registers 11⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 17
    indices := Function.update s.indices 4 (s.indices 4+2)
    registers := Function.update (Function.update s.registers 3 (inputCoefficient s).re) 4 (inputCoefficient s).im}

def scaled (s : MachineState) : MachineState :=
  {s with
    pc := 19
    registers := Function.update (Function.update s.registers 3 (s.registers 3*s.registers 0)) 4
      (s.registers 4*s.registers 0)}

def written (s : MachineState) : MachineState :=
  {s with
    pc := 28
    indices := Function.update (Function.update s.indices 5 (s.indices 5-2)) 6 (s.indices 6+2)
    memory := Function.update (Function.update (Function.update (Function.update s.memory
      (s.indices 5) (s.registers 3)) (s.indices 5+1) (s.registers 4))
      (s.indices 6) (s.registers 1)) (s.indices 6+1) (s.registers 2)}

def updated (s : MachineState) : MachineState :=
  let d : ℝ := ((s.indices 1+1:ℕ):ℝ)
  let u := s.registers 1*s.registers 10-s.registers 2*s.registers 11
  let v := s.registers 1*s.registers 11+s.registers 2*s.registers 10
  let r := Function.update s.registers 7 d
  let r := Function.update r 5 u
  let r := Function.update r 6 v
  let r := Function.update r 8 (s.registers 2*s.registers 10)
  let r := Function.update r 1 (u/d)
  let r := Function.update r 2 (v/d)
  {s with
    pc := 39
    indices := Function.update s.indices 7 (s.indices 1+1)
    registers := Function.update r 0 (s.registers 0*d)}

def bodyResult (s : MachineState) : MachineState := updated (written (scaled (loaded s)))

theorem scalingProgram_length : scalingProgram.length=41 := rfl
theorem guard_fetch : scalingProgram[12]?=some (.indexBranchLT 1 0 13 40) := rfl
theorem increment_fetch : scalingProgram[39]?=some (.indexAdd 1 1 2 12) := rfl
theorem halt_fetch : scalingProgram[40]?=some .halt := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute scalingProgram 12 s=some (ready s) := by
  simp [execute,step,scalingProgram,ready,hpc,Nat.mul_comm]

theorem load_execute (s : MachineState) (hpc : s.pc=13) (hOne : s.indices 2=1) :
    execute scalingProgram 4 s=some (loaded s) := by
  simp [execute,step,scalingProgram,loaded,inputCoefficient,hpc,hOne]

theorem scale_execute (s : MachineState) (hpc : s.pc=17) :
    execute scalingProgram 2 s=some (scaled s) := by
  simp [execute,step,scalingProgram,scaled,hpc]

theorem write_execute (s : MachineState) (hpc : s.pc=19)
    (hOne : s.indices 2=1) (hTwo : s.indices 3=2) :
    execute scalingProgram 9 s=some (written s) := by
  simp [execute,step,scalingProgram,written,hpc,hOne,hTwo]

theorem update_execute (s : MachineState) (hpc : s.pc=28) (hOne : s.indices 2=1) :
    execute scalingProgram 11 s=some (updated s) := by
  have hD : (s.indices 1:ℝ)+1≠0 := by positivity
  simp [execute,step,scalingProgram,updated,hpc,hOne,hD]
  funext r
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem body_execute (s : MachineState) (hpc : s.pc=13)
    (hOne : s.indices 2=1) (hTwo : s.indices 3=2) :
    execute scalingProgram 26 s=some (bodyResult s) := by
  have hL := load_execute s hpc hOne
  have hS := scale_execute (loaded s) rfl
  have hW := write_execute (scaled (loaded s)) rfl (by simpa [scaled,loaded] using hOne)
    (by simpa [scaled,loaded] using hTwo)
  have hU := update_execute (written (scaled (loaded s))) rfl (by simpa [written,scaled,loaded] using hOne)
  rw [show 26=4+(2+(9+11)) by decide,execute_add,hL,Option.bind_some,
    execute_add,hS,Option.bind_some,execute_add,hW,Option.bind_some]
  exact hU

theorem body_memory (s : MachineState) :
    ∀ x, (x < s.indices 5 ∨ s.indices 5+2 ≤ x) →
      (x < s.indices 6 ∨ s.indices 6+2 ≤ x) → (bodyResult s).memory x=s.memory x := by
  intro x hF hG
  simp [bodyResult,updated,written,scaled,loaded,
    Function.update_of_ne (by omega : x≠s.indices 5),Function.update_of_ne (by omega : x≠s.indices 5+1),
    Function.update_of_ne (by omega : x≠s.indices 6),Function.update_of_ne (by omega : x≠s.indices 6+1)]

theorem body_forward_value (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 6) 0=currentExponential s := by
  apply Complex.ext <;> simp [bodyResult,updated,written,scaled,loaded,readComplex,currentExponential]

theorem body_reverse_value (s : MachineState)
    (hSeparate : s.indices 5+2 ≤ s.indices 6 ∨ s.indices 6+2 ≤ s.indices 5) :
    readComplex (bodyResult s).memory (s.indices 5) 0=inputCoefficient s*(s.registers 0:ℂ) := by
  have h00 : s.indices 5≠s.indices 6 := by omega
  have h01 : s.indices 5≠s.indices 6+1 := by omega
  have h10 : s.indices 5+1≠s.indices 6 := by omega
  have h11 : s.indices 5+1≠s.indices 6+1 := by omega
  apply Complex.ext <;>
    simp [bodyResult,updated,written,scaled,loaded,readComplex,inputCoefficient,
      Complex.mul_re,Complex.mul_im,Function.update_of_ne h00,Function.update_of_ne h01,
      Function.update_of_ne h10,Function.update_of_ne h11]

theorem body_factorial (s : MachineState) :
    (bodyResult s).registers 0=s.registers 0*((s.indices 1+1:ℕ):ℝ) := by
  simp [bodyResult,updated,written,scaled,loaded]

theorem body_exponential (s : MachineState) :
    currentExponential (bodyResult s)=currentExponential s*center s/((s.indices 1+1:ℕ):ℂ) := by
  have hD : (s.indices 1:ℝ)+1≠0 := by positivity
  apply Complex.ext <;>
    simp [bodyResult,updated,written,scaled,loaded,currentExponential,center,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
    field_simp [hD] <;> ring

theorem body_indices (s : MachineState) :
    ∀ r, r≠4 → r≠5 → r≠6 → r≠7 → (bodyResult s).indices r=s.indices r := by
  intro r h4 h5 h6 h7
  simp [bodyResult,updated,written,scaled,loaded,Function.update_of_ne h4,Function.update_of_ne h5,
    Function.update_of_ne h6,Function.update_of_ne h7]

theorem body_registers (s : MachineState) :
    ∀ r, 9 ≤ r → (bodyResult s).registers r=s.registers r := by
  intro r hr
  simp [bodyResult,updated,written,scaled,loaded,
    Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
    Function.update_of_ne (by omega : r≠2),Function.update_of_ne (by omega : r≠3),
    Function.update_of_ne (by omega : r≠4),Function.update_of_ne (by omega : r≠5),
    Function.update_of_ne (by omega : r≠6),Function.update_of_ne (by omega : r≠7),
    Function.update_of_ne (by omega : r≠8)]

end NLATaylorScalingMachine
end
