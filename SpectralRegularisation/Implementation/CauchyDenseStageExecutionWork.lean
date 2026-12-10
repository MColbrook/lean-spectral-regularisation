module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

namespace NLACauchyDenseStageExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def configuredProgram (assignments : List Assignment) (callee : Program) : Program :=
 sequenceProgram (program assignments) callee

theorem configured_execute (assignments : List Assignment) (callee : Program)
 (s final : MachineState) (hp : s.pc=0) (ticks : ℕ)
 (hc : execute callee ticks {run assignments s with pc:=0}=some final) :
 execute (configuredProgram assignments callee) (assignments.length+1+ticks) s=
  some (relocateState (program assignments).length final) := by
 obtain ⟨he,hh,_⟩:=program_correct assignments s hp
 exact execute_sequence (program assignments) callee s (run assignments s) final
  assignments.length ticks he hh hc

theorem configured_halted (assignments : List Assignment) (callee : Program)
 (final : MachineState) (hh : Halted callee final) :
 Halted (configuredProgram assignments callee) (relocateState (program assignments).length final) :=
 halted_sequence (program assignments) callee final hh

theorem relocated_memory (offset : ℕ) (s : MachineState) :
 (relocateState offset s).memory=s.memory := by rfl

theorem relocated_indices (offset : ℕ) (s : MachineState) :
 (relocateState offset s).indices=s.indices := by rfl

theorem relocated_reals (offset : ℕ) (s : MachineState) :
 (relocateState offset s).registers=s.registers := by rfl

end NLACauchyDenseStageExecution
