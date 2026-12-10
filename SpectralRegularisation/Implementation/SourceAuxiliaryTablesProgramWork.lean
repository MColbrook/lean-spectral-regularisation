module

public import SpectralRegularisation.Implementation.SourceAuxiliaryNodeLoopWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryTablesProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

structure Inputs (n left right : ℕ) (s : MachineState) : Prop where
  order : s.indices 7400=n
  left_eq : s.indices 7401=left
  right_eq : s.indices 7402=right

def argumentProgram (offset : ℚ) (target : ℕ) : Program := [
  .literal 8 offset 1,.indexLiteral 7 0 2,.indexAdd 0 7400 7 3,.indexAdd 17 target 7 4,.halt]

def argumentsReady (offset : ℚ) (target : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update s.indices 7 0) 0 (s.indices 7400)) 17 (s.indices target)
    registers:=Function.update s.registers 8 offset}

def sources : List Program := [argumentProgram 8 7401,NLASourceAuxiliaryNodeProgram.nodeProgram,
  argumentProgram 12 7402,NLASourceAuxiliaryNodeProgram.nodeProgram]

def tablesProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

theorem arguments_execute (offset : ℚ) (target : ℕ) (ht : 18 ≤ target) (s : MachineState) (hpc : s.pc=0) :
    execute (argumentProgram offset target) 4 s=some (argumentsReady offset target s) := by
  have h0 : target≠0 := by omega
  have h7 : target≠7 := by omega
  simp [execute,step,argumentProgram,argumentsReady,hpc,h0,h7]

theorem arguments_halted (offset : ℚ) (target : ℕ) (s : MachineState) :
    Halted (argumentProgram offset target) (argumentsReady offset target s) := by
  rfl

theorem arguments_values (offset : ℚ) (target n destination : ℕ) (s : MachineState)
    (hN : s.indices 7400=n) (hD : s.indices target=destination) :
    (argumentsReady offset target s).indices 0=n ∧
    (argumentsReady offset target s).indices 17=destination ∧
    (argumentsReady offset target s).registers 8=offset := by
  simp [argumentsReady,hN,hD]

theorem arguments_index_frame (offset : ℚ) (target : ℕ) (s : MachineState) (i : ℕ) (hi : 18 ≤ i) :
    (argumentsReady offset target s).indices i=s.indices i := by
  simp only [argumentsReady,Function.update_apply]
  split_ifs <;> omega

theorem arguments_real_frame (offset : ℚ) (target : ℕ) (s : MachineState) (i : ℕ) (hi : 9 ≤ i) :
    (argumentsReady offset target s).registers i=s.registers i := by
  simp [argumentsReady,Function.update_of_ne (by omega : i≠8)]

theorem tablesProgram_length : tablesProgram.length=39 := rfl

end NLASourceAuxiliaryTablesProgram
