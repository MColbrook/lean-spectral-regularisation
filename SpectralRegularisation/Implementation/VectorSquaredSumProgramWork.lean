module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorSquaredSumProgram
open DeterministicSpectralRegularisation
open scoped BigOperators

def value (count stride source : ℕ) (memory : ℕ→ℝ) : ℝ :=
  ∑ j ∈ Finset.range count, (memory (source+2*stride*j)^2+memory (source+2*stride*j+1)^2)

def squaredSumProgram : Program := [
  .indexLiteral 59100 0 1,.indexLiteral 59103 1 2,.indexLiteral 59104 2 3,
  .indexMul 59102 59002 59104 4,.indexAdd 59101 59001 59100 5,.literal 64 0 6,
  .indexBranchLT 59100 59000 7 16,.read 65 59101 8,.mul 65 65 65 9,
  .indexAdd 59105 59101 59103 10,.read 66 59105 11,.mul 66 66 66 12,
  .add 64 64 65 13,.add 64 64 66 14,.indexAdd 59101 59101 59102 15,
  .indexAdd 59100 59100 59103 6,.halt]

def initialState (s : MachineState) : MachineState :=
  {s with
    pc := 6
    registers := Function.update s.registers 64 0
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 59100 0) 59103 1) 59104 2) 59102 (2*s.indices 59002))
      59101 (s.indices 59001)}

def iterationState (s : MachineState) : MachineState :=
  let re:=s.memory (s.indices 59101)
  let im:=s.memory (s.indices 59101+1)
  {s with
    pc := 6
    registers := Function.update (Function.update (Function.update s.registers 65 (re*re))
      66 (im*im)) 64 (s.registers 64+re*re+im*im)
    indices := Function.update (Function.update (Function.update s.indices
      59105 (s.indices 59101+1)) 59101 (s.indices 59101+s.indices 59102))
      59100 (s.indices 59100+1)}

def endingState (s : MachineState) : MachineState := {s with pc := 16}

theorem initial_execution (s : MachineState) (hp : s.pc=0) :
    execute squaredSumProgram 6 s=some (initialState s) := by
  simp [execute,step,squaredSumProgram,hp,initialState,Nat.mul_comm]

theorem iteration_execution (s : MachineState) (hp : s.pc=6)
    (hguard : s.indices 59100<s.indices 59000) (hone : s.indices 59103=1) :
    execute squaredSumProgram 10 s=some (iterationState s) := by
  simp [execute,step,squaredSumProgram,hp,hguard,hone,iterationState]

theorem ending_execution (s : MachineState) (hp : s.pc=6)
    (hguard : ¬s.indices 59100<s.indices 59000) :
    execute squaredSumProgram 1 s=some (endingState s) := by
  simp [execute,step,squaredSumProgram,hp,hguard,endingState]

theorem ending_halted (s : MachineState) : Halted squaredSumProgram (endingState s) := by
  simp [Halted,squaredSumProgram,endingState]

end NLAVectorSquaredSumProgram
