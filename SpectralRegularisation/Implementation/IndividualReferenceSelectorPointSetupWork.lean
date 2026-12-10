module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Actual point setup reads its center and constructs the first other
index by an ordinary branch. Both branches take exactly two steps.
One and two are installed internally, including arbitrary initial registers. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointSetup
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector

def setupProgram : Program := [
  .indexLiteral 114131 1 1,.indexLiteral 114132 2 2,
  .indexMul 114133 114106 114132 3,.indexAdd 114134 114101 114133 4,
  .read 0 114134 5,.indexAdd 114135 114134 114131 6,.read 1 114135 7,
  .indexBranchLT 114106 114131 8 9,
  .indexLiteral 114110 1 10,.indexLiteral 114110 0 10,.halt]

def loaded (s : MachineState) : MachineState :=
  {s with
    pc:=7
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 114131 1) 114132 2) 114133 (2*s.indices 114106))
      114134 (s.indices 114101+2*s.indices 114106))
      114135 (s.indices 114101+2*s.indices 114106+1)
    registers:=Function.update (Function.update s.registers
      0 (s.memory (s.indices 114101+2*s.indices 114106)))
      1 (s.memory (s.indices 114101+2*s.indices 114106+1))}

def finished (s : MachineState) : MachineState :=
  {loaded s with
    pc:=10
    indices:=Function.update (loaded s).indices 114110 (firstOther (s.indices 114106))}

theorem program_length : setupProgram.length=11 := by decide

theorem load_execute (s : MachineState) (hp : s.pc=0) :
    execute setupProgram 7 s=some (loaded s) := by
  simp [execute,step,setupProgram,hp,loaded,Nat.mul_comm]

theorem branch_execute (s : MachineState) :
    execute setupProgram 2 (loaded s)=some (finished s) := by
  by_cases h : s.indices 114106=0
  · simp [execute,step,setupProgram,loaded,finished,firstOther,h]
  · have hh : ¬s.indices 114106<1 := by omega
    simp [execute,step,setupProgram,loaded,finished,firstOther,h,hh]

theorem program_correct (s : MachineState) (hp : s.pc=0) :
    execute setupProgram 9 s=some (finished s) := by
  rw [show (9:ℕ)=7+2 by decide,execute_add,load_execute s hp,Option.bind_some]
  exact branch_execute s

theorem program_halted (s : MachineState) : Halted setupProgram (finished s) := by
  simp [Halted,setupProgram,finished]

theorem finished_values (s : MachineState) :
    (finished s).indices 114131=1 ∧ (finished s).indices 114132=2 ∧
    (finished s).indices 114110=firstOther (s.indices 114106) ∧
    (finished s).registers 0=s.memory (s.indices 114101+2*s.indices 114106) ∧
    (finished s).registers 1=s.memory (s.indices 114101+2*s.indices 114106+1) := by
  simp [finished,loaded]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory := rfl

theorem finished_registers (s : MachineState) (i : ℕ) (hi : 2 ≤ i) :
    (finished s).registers i=s.registers i := by
  have h0 : i≠0 := by omega
  have h1 : i≠1 := by omega
  simp [finished,loaded,h0,h1]

theorem finished_indices (s : MachineState) (i : ℕ) (hj : i≠114110)
    (h1 : i≠114131) (h2 : i≠114132) (h3 : i≠114133)
    (h4 : i≠114134) (h5 : i≠114135) :
    (finished s).indices i=s.indices i := by
  simp [finished,loaded,hj,h1,h2,h3,h4,h5]

end NLAIndividualReferenceSelectorPointSetup
end
