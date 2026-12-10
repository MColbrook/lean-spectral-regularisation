module

public import SpectralRegularisation.Implementation.NormBisectionAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLANormBisectionProgram
open DeterministicSpectralRegularisation NLANormBisectionAlgebra

def bisectionProgram : Program := [
  .literal 7 2 1,.div 3 1 7 2,
  .add 4 3 1 3,.div 4 4 7 4,.mul 5 4 4 5,.branchLT 5 0 6 7,.copy 3 4 8,.copy 1 4 8,
  .add 4 3 1 9,.div 4 4 7 10,.mul 5 4 4 11,.branchLT 5 0 12 13,.copy 3 4 14,.copy 1 4 14,
  .add 4 3 1 15,.div 4 4 7 16,.mul 5 4 4 17,.branchLT 5 0 18 19,.copy 3 4 20,.copy 1 4 20,
  .mul 2 1 1 21,.halt]

def initialState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update (Function.update s.registers 7 2) 3 (s.registers 1/2)}

def roundState (next : ℕ) (s : MachineState) : MachineState :=
  let midpoint:=(s.registers 3+s.registers 1)/2
  let registers := Function.update (Function.update s.registers 4 midpoint) 5 (midpoint^2)
  {s with
    pc := next
    registers := if midpoint^2<s.registers 0 then
    Function.update registers 3 midpoint else Function.update registers 1 midpoint}

def finalState (s : MachineState) : MachineState :=
  {s with
    pc := 21
    registers := Function.update s.registers 2 (s.registers 1^2)}

theorem initial_execution (s : MachineState) (hp : s.pc=0) :
    execute bisectionProgram 2 s=some (initialState s) := by
  norm_num [execute,step,bisectionProgram,hp,initialState]

theorem round_execution (b next : ℕ) (s : MachineState)
    (hPosition : (b=2 ∧ next=8) ∨ (b=8 ∧ next=14) ∨ (b=14 ∧ next=20))
    (hp : s.pc=b) (htwo : s.registers 7=2) :
    execute bisectionProgram 5 s=some (roundState next s) := by
  rcases hPosition with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    by_cases h : ((s.registers 3+s.registers 1)/2)^2<s.registers 0 <;>
    simp only [pow_two] at h <;>
    norm_num [execute,step,bisectionProgram,hp,htwo,roundState,pow_two,h]

theorem final_execution (s : MachineState) (hp : s.pc=20) :
    execute bisectionProgram 1 s=some (finalState s) := by
  simp [execute,step,bisectionProgram,hp,finalState,pow_two]

theorem final_halted (s : MachineState) : Halted bisectionProgram (finalState s) := by
  simp [Halted,bisectionProgram,finalState]

theorem round_pair (next : ℕ) (s : MachineState) :
    ((roundState next s).registers 3,(roundState next s).registers 1)=
      halfStep (s.registers 0) (s.registers 3,s.registers 1) := by
  dsimp only [roundState,halfStep]
  split_ifs <;> simp

theorem round_input (next : ℕ) (s : MachineState) : (roundState next s).registers 0=s.registers 0 := by
  dsimp only [roundState]
  split_ifs <;> simp

theorem round_two (next : ℕ) (s : MachineState) : (roundState next s).registers 7=s.registers 7 := by
  dsimp only [roundState]
  split_ifs <;> simp

end NLANormBisectionProgram
