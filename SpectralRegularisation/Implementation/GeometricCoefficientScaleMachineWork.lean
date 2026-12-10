module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.ComplexProjectionMemoryWork

@[expose] public section

/-! In-place complex coefficient scaling by a computed geometric sequence.
Inputs: Nat0=count,Nat15=base,real8=initial multiplier,real9=step.
Every coefficient read, multiply, store and pointer/counter update is charged.
The load/store proof pattern reuses the attributed checked word machines;
the multiplier update is ordinary field multiplication, including zero. -/
noncomputable section
set_option autoImplicit false
namespace NLAGeometricCoefficientScaleMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexProjectionMemory

def scaleProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 3 2 3,
  .indexAdd 4 15 1 4,.copy 2 8 5,.indexBranchLT 1 0 6 16,
  .read 0 4 7,.indexAdd 5 4 2 8,.read 1 5 9,
  .mul 0 0 2 10,.mul 1 1 2 11,.write 4 0 12,.write 5 1 13,
  .mul 2 2 9 14,.indexAdd 4 4 3 15,.indexAdd 1 1 2 5,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc:=5,
    indices:=Function.update (Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 2) 4 (s.indices 15),
    registers:=Function.update s.registers 2 (s.registers 8)}

def loaded (s : MachineState) : MachineState :=
  {s with
    pc:=9,
    indices:=Function.update s.indices 5 (s.indices 4+1),
    registers:=Function.update (Function.update s.registers 0 (s.memory (s.indices 4))) 1 (s.memory (s.indices 4+1))}

def fields (s : MachineState) : MachineState :=
  {s with
    pc:=11,
    registers:=Function.update (Function.update s.registers 0 (s.registers 0*s.registers 2)) 1 (s.registers 1*s.registers 2)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc:=13,
    memory:=Function.update (Function.update s.memory (s.indices 4) (s.registers 0)) (s.indices 5) (s.registers 1)}

def advanced (s : MachineState) : MachineState :=
  {s with
    pc:=5,
    registers:=Function.update s.registers 2 (s.registers 2*s.registers 9),
    indices:=Function.update (Function.update s.indices 4 (s.indices 4+s.indices 3)) 1 (s.indices 1+s.indices 2)}

def bodyResult (s : MachineState) : MachineState := advanced (stored (fields (loaded s)))

theorem scaleProgram_length : scaleProgram.length=17 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute scaleProgram 5 s=some (ready s) := by
  simp [execute,step,scaleProgram,ready,hpc]

theorem body_execute (s : MachineState) (hpc : s.pc=5)
    (hGuard : s.indices 1 < s.indices 0) (hOne : s.indices 2=1) (hTwo : s.indices 3=2) :
    execute scaleProgram 11 s=some (bodyResult s) := by
  simp [execute,step,scaleProgram,hpc,hGuard,hOne,hTwo,bodyResult,advanced,stored,fields,loaded]

theorem finish_execute (s : MachineState) (hpc : s.pc=5)
    (hGuard : ¬s.indices 1 < s.indices 0) :
    execute scaleProgram 1 s=some {s with pc:=16} := by
  simp [execute,step,scaleProgram,hpc,hGuard]

theorem scale_halted (s : MachineState) (hpc : s.pc=16) : Halted scaleProgram s := by
  simp [Halted,scaleProgram,hpc]

theorem ready_values (s : MachineState) :
    (ready s).indices 0=s.indices 0 ∧ (ready s).indices 1=0 ∧
      (ready s).indices 2=1 ∧ (ready s).indices 3=2 ∧
      (ready s).indices 4=s.indices 15 ∧ (ready s).registers 2=s.registers 8 ∧
      (ready s).memory=s.memory ∧
      (∀ i,6 ≤ i → (ready s).indices i=s.indices i) ∧
      (∀ i,3 ≤ i → (ready s).registers i=s.registers i) := by
  refine ⟨by simp [ready],by simp [ready],by simp [ready],by simp [ready],
    by simp [ready],by simp [ready],rfl,?_,?_⟩
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2),
      Function.update_of_ne (by omega : i≠3),Function.update_of_ne (by omega : i≠4)]
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠2)]

theorem body_memory (s : MachineState) :
    (bodyResult s).memory=storePair s.memory (s.indices 4) (s.indices 4+1)
      (readComplex s.memory (s.indices 4) 0*(s.registers 2:ℂ)) := by
  simp [bodyResult,advanced,stored,fields,loaded,storePair,readComplex,Complex.mul_re,Complex.mul_im]

theorem body_frames (s : MachineState) (hOne : s.indices 2=1) (hTwo : s.indices 3=2) :
    (bodyResult s).pc=5 ∧ (bodyResult s).indices 0=s.indices 0 ∧
      (bodyResult s).indices 1=s.indices 1+1 ∧ (bodyResult s).indices 2=1 ∧
      (bodyResult s).indices 3=2 ∧ (bodyResult s).indices 4=s.indices 4+2 ∧
      (bodyResult s).registers 2=s.registers 2*s.registers 9 ∧
      (∀ i,6 ≤ i → (bodyResult s).indices i=s.indices i) ∧
      (∀ i,3 ≤ i → (bodyResult s).registers i=s.registers i) := by
  refine ⟨rfl,by simp [bodyResult,advanced,stored,fields,loaded],?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bodyResult,advanced,stored,fields,loaded,hOne]
  · simp [bodyResult,advanced,stored,fields,loaded,hOne]
  · simp [bodyResult,advanced,stored,fields,loaded,hTwo]
  · simp [bodyResult,advanced,stored,fields,loaded,hTwo]
  · simp [bodyResult,advanced,stored,fields,loaded]
  · intro i hi
    simp [bodyResult,advanced,stored,fields,loaded,
      Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠4),Function.update_of_ne (by omega : i≠5)]
  · intro i hi
    simp [bodyResult,advanced,stored,fields,loaded,
      Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2)]

theorem body_memory_outside (s : MachineState) (x : ℕ)
    (hx : x < s.indices 4 ∨ s.indices 4+2 ≤ x) : (bodyResult s).memory x=s.memory x := by
  rw [body_memory]
  exact storePair_outside _ _ _ _ x (by omega) (by omega)

theorem body_word (s : MachineState) :
    readComplex (bodyResult s).memory (s.indices 4) 0=
      readComplex s.memory (s.indices 4) 0*(s.registers 2:ℂ) := by
  rw [body_memory]
  apply Complex.ext
  · simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using
      storePair_re s.memory (s.indices 4) (s.indices 4+1)
        (readComplex s.memory (s.indices 4) 0*(s.registers 2:ℂ)) (by omega)
  · simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using
      storePair_im s.memory (s.indices 4) (s.indices 4+1)
        (readComplex s.memory (s.indices 4) 0*(s.registers 2:ℂ))

end NLAGeometricCoefficientScaleMachine
end
