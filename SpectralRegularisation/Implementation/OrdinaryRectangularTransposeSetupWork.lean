module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeProgramWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAOrdinaryRectangularTransposeProgram

theorem setup_execution (b next : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block b=call b next (program args)) (s : MachineState)
    (hpc : s.pc=address b) :
    execute transposeProgram (args.length+1) s=some (prepared b next args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b next args s).memory=s.memory := by
  dsimp only [prepared,callResult]
  rw [run_memory]

theorem prepared_registers (b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared b next args s).registers=s.registers := by
  dsimp only [prepared,callResult]
  rw [run_reals]

theorem prepared_index (b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult]
  exact run_index_outside args {s with pc := 0} r hOut

theorem initial_values (s : MachineState) :
    (run initialAssignments s).indices 3230=0 ∧
    (run initialAssignments s).indices 3231=1 ∧
    (run initialAssignments s).indices 3232=2 ∧
    (run initialAssignments s).indices 3233=2*s.indices 3201 ∧
    (run initialAssignments s).indices 3234=2*s.indices 3200 ∧
    (run initialAssignments s).indices 3235=s.indices 3202 ∧
    (run initialAssignments s).indices 3236=s.indices 3203 := by
  simp [initialAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem gather_values (s : MachineState) :
    (run gatherAssignments s).indices 0=s.indices 3200 ∧
    (run gatherAssignments s).indices 16=s.indices 3235 ∧
    (run gatherAssignments s).indices 17=s.indices 3236 ∧
    (run gatherAssignments s).indices 20=s.indices 3201 := by
  simp [gatherAssignments,run,applyAssignment,value,destination]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 3230=s.indices 3230+s.indices 3231 ∧
    (run advanceAssignments s).indices 3235=s.indices 3235+s.indices 3232 ∧
    (run advanceAssignments s).indices 3236=s.indices 3236+s.indices 3234 := by
  simp [advanceAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 0=s.indices 3200 ∧
    (run returnAssignments s).indices 1=s.indices 3201 ∧
    (run returnAssignments s).indices 16=s.indices 3203 ∧
    (run returnAssignments s).indices 17=s.indices 3236 := by
  simp [returnAssignments,run,applyAssignment,value,destination]

theorem transposeProgram_length : transposeProgram.length=47 := by
  simp [transposeProgram,block,call,initialAssignments,gatherAssignments,advanceAssignments,
    returnAssignments,program_length,NLAToomStridedGather.gatherProgram_length,List.range_succ]

end NLAOrdinaryRectangularTransposeSetup
