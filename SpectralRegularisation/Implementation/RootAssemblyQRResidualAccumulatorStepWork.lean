module

public import SpectralRegularisation.Implementation.PositivePowerBisectionMachineWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation
/-- Natural words 105 and 106 hold the base address and complex column length.
The program reads the consecutive real/imaginary words once. -/
def packedEnergyProgram:Program:=[
 .indexLiteral 99 1 1,.indexAdd 98 106 106 2,.indexAdd 98 105 98 3,
 .indexLiteral 97 0 4,.indexAdd 97 105 97 5,.literal 10 0 6,
 .indexBranchLT 97 98 7 11,.read 11 97 8,.mul 11 11 11 9,
 .add 10 10 11 10,.indexAdd 97 97 99 6,.halt]

def wordEnergy (mem:ℕ→ℝ) (p:ℕ) (n:ℕ):ℝ:=match n with
 | 0 => 0
 | n+1 => (mem p)^2 + wordEnergy mem (p+1) n

def energyStart (s:MachineState):MachineState:=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update s.indices 99 1) 98
      (s.indices 105+(s.indices 106+s.indices 106))) 97 (s.indices 105)
    registers := Function.update s.registers 10 0}

def energyNext (s:MachineState):MachineState:=
  {s with
    pc := 6
    indices := Function.update s.indices 97 (s.indices 97+1)
    registers := Function.update (Function.update s.registers 11 ((s.memory (s.indices 97))*(s.memory (s.indices 97))))
      10 (s.registers 10+(s.memory (s.indices 97))*(s.memory (s.indices 97)))}

theorem initialize_energy (s:MachineState) (h:s.pc=0):
    execute packedEnergyProgram 6 s=some (energyStart s):=by
  simp [packedEnergyProgram,energyStart,execute,step,h,Function.update_idem]

theorem one_energy_word (s:MachineState) (h:s.pc=6) (one:s.indices 99=1)
    (remaining:s.indices 97<s.indices 98):
    execute packedEnergyProgram 5 s=some (energyNext s):=by
  simp [packedEnergyProgram,energyNext,execute,step,h,one,remaining,Function.update_idem]

theorem stop_energy (s:MachineState) (h:s.pc=6) (done:s.indices 97=s.indices 98):
    execute packedEnergyProgram 1 s=some {s with pc:=11} ∧ Halted packedEnergyProgram {s with pc:=11}:=by
  exact ⟨by simp [packedEnergyProgram,execute,step,h,done],rfl⟩
end NLARootMixedQR
end
