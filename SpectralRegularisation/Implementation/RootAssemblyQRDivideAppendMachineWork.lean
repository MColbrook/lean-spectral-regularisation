module

public import SpectralRegularisation.Implementation.PositivePowerBisectionMachineWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

def divideAppend:Program:=[
  .indexLiteral 99 1 1,.indexLiteral 95 0 2,.indexAdd 96 105 95 3,.indexAdd 97 31 95 4,
  .indexAdd 107 31 95 5,.indexAdd 98 106 106 6,.indexAdd 108 31 98 7,
  .indexBranchLT 97 108 8 13,.read 11 96 9,.div 11 11 14 10,.write 97 11 11,
  .indexAdd 96 96 99 12,.indexAdd 97 97 99 7,.write 108 14 14,
  .indexAdd 97 108 99 15,.literal 11 0 16,.write 97 11 17,.indexAdd 31 97 99 18,.halt]

def divideStart (s:MachineState):MachineState:=
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 99 1) 95 0) 96 (s.indices 105)) 97 (s.indices 31))
      107 (s.indices 31)) 98 (s.indices 106+s.indices 106)) 108 (s.indices 31+(s.indices 106+s.indices 106))}

def divideNext (s:MachineState):MachineState:=
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 96 (s.indices 96+1)) 97 (s.indices 97+1)
    registers := Function.update s.registers 11 (s.memory (s.indices 96)/s.registers 14)
    memory := Function.update s.memory (s.indices 97) (s.memory (s.indices 96)/s.registers 14)}

def divideFinish (s:MachineState):MachineState:=
  {s with
    pc := 18
    indices := Function.update (Function.update s.indices 97 (s.indices 108+1)) 31 (s.indices 108+1+1)
    registers := Function.update s.registers 11 0
    memory := Function.update (Function.update s.memory (s.indices 108) (s.registers 14)) (s.indices 108+1) 0}

theorem divide_initialize (s:MachineState) (pc:s.pc=0):
    execute divideAppend 7 s=some (divideStart s):=by
  simp [divideAppend,divideStart,execute,step,pc]

theorem divide_one (s:MachineState) (pc:s.pc=7) (one:s.indices 99=1) (pos:s.registers 14≠0)
    (go:s.indices 97<s.indices 108):
    execute divideAppend 6 s=some (divideNext s):=by
  simp [divideAppend,divideNext,execute,step,pc,one,pos,go,Function.update_idem]

theorem divide_finish (s:MachineState) (pc:s.pc=7) (one:s.indices 99=1) (done:s.indices 97=s.indices 108):
    execute divideAppend 6 s=some (divideFinish s) ∧ Halted divideAppend (divideFinish s):=by
  exact ⟨by simp [divideAppend,divideFinish,execute,step,pc,one,done],rfl⟩
end NLARootMixedQR
end
