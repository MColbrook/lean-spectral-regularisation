module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroRateResultWork

@[expose] public section

noncomputable section
namespace NLABrentKungScalarOutput
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

/-- An actual one-coefficient ordinary output. Input16 is a fresh pointer;
29300 is the natural scalar, later set by the executed zero/constant branch. -/
def scalarProgram : Program := [
  .indexLiteral 29301 1 1,.indexLiteral 29302 2 2,
  .indexAdd 29303 16 29301 3,.indexToReal 0 29300 4,.literal 1 0 5,
  .write 16 0 6,.write 29303 1 7,.indexLiteral 0 1 8,
  .indexAdd 17 16 29302 9,.halt]

def scalarResult (s : MachineState) : MachineState :=
  {s with
    pc:=9
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 29301 1) 29302 2) 29303 (s.indices 16+1)) 0 1) 17 (s.indices 16+2)
    registers:=Function.update (Function.update s.registers 0 (s.indices 29300 : ℝ)) 1 0
    memory:=Function.update (Function.update s.memory (s.indices 16) (s.indices 29300 : ℝ))
      (s.indices 16+1) 0}

theorem scalarProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute scalarProgram 9 s=some (scalarResult s) := by
  simp [execute,step,scalarProgram,scalarResult,hpc]

theorem scalarProgram_halted (s : MachineState) : Halted scalarProgram (scalarResult s) := rfl

theorem scalarResult_output (s : MachineState) :
    (scalarResult s).indices 0=1 ∧ (scalarResult s).indices 16=s.indices 16 ∧
    (scalarResult s).indices 17=s.indices 16+2 ∧
    (∀ i<1,readComplex (scalarResult s).memory (s.indices 16) i=
      (C (s.indices 29300 : ℂ)).coeff i) := by
  refine ⟨by simp [scalarResult],by simp [scalarResult],by simp [scalarResult],?_⟩
  intro i hi
  have hi0 : i=0 := by omega
  subst i
  apply Complex.ext <;> simp [scalarResult,readComplex]

theorem scalarResult_memory (s : MachineState) (x : ℕ)
    (hx : x<s.indices 16 ∨ s.indices 16+2 ≤ x) : (scalarResult s).memory x=s.memory x := by
  simp [scalarResult,Function.update_of_ne (by omega : x ≠ s.indices 16),
    Function.update_of_ne (by omega : x ≠ s.indices 16+1)]

theorem scalarResult_indices (s : MachineState) (i : ℕ) (hi : 29400 ≤ i) :
    (scalarResult s).indices i=s.indices i := by
  simp [scalarResult,Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 17),Function.update_of_ne (by omega : i ≠ 29301),
    Function.update_of_ne (by omega : i ≠ 29302),Function.update_of_ne (by omega : i ≠ 29303)]

theorem scalarResult_registers (s : MachineState) (i : ℕ) (hi : 2 ≤ i) :
    (scalarResult s).registers i=s.registers i := by
  simp [scalarResult,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1)]

end NLABrentKungScalarOutput
end
