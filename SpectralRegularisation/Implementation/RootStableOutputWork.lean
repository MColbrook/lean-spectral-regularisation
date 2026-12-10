module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Stable live output storage for root recursion. Reserve2m words by charged
natural address arithmetic before any nonbase workspace is used. On return,
recover that output base from the saved workspace start. Dead child scratch
can then be reused: no memory initialization or allocation-sized loop occurs.
The program does not assert a whole recursive root execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStableOutput
open DeterministicSpectralRegularisation NLANaturalIndexCode

def reserveAssignments : List Assignment := [
  .literal 33514 0,.literal 33529 2,.mul 33529 0 33529,.add 17 17 33529]

def outputAssignments : List Assignment := [
  .literal 33514 0,.literal 33529 2,.mul 33529 33300 33529,.sub 20 33303 33529]

def reserveProgram : Program := program reserveAssignments

def outputProgram : Program := program outputAssignments

theorem program_lengths : reserveProgram.length=5 ∧ outputProgram.length=5 := by
  simp [reserveProgram,outputProgram,program_length,reserveAssignments,outputAssignments]

theorem reserve_values (m arena : ℕ) (s : MachineState)
    (hM : s.indices 0=m) (hArena : s.indices 17=arena) :
    (run reserveAssignments s).indices 17=arena+2*m ∧
      (run reserveAssignments s).indices 0=m ∧ (run reserveAssignments s).indices 5=s.indices 5 ∧
      (run reserveAssignments s).indices 33000=s.indices 33000 ∧
      (run reserveAssignments s).memory=s.memory ∧ (run reserveAssignments s).registers=s.registers := by
  simp [reserveAssignments,run,applyAssignment,value,destination,hM,hArena,Nat.mul_comm]

theorem output_values (m arena : ℕ) (s : MachineState)
    (hM : s.indices 33300=m) (hWork : s.indices 33303=arena+2*m) :
    (run outputAssignments s).indices 20=arena ∧
      (run outputAssignments s).indices 33300=m ∧
      (run outputAssignments s).indices 33303=arena+2*m ∧
      (run outputAssignments s).memory=s.memory ∧ (run outputAssignments s).registers=s.registers := by
  simp [outputAssignments,run,applyAssignment,value,destination,hM,hWork,Nat.mul_comm]

theorem high_frame (args : List Assignment) (hArgs : args=reserveAssignments ∨ args=outputAssignments)
    (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [reserveAssignments,outputAssignments,destination] <;> omega

theorem reserve_execute (s : MachineState) (hpc : s.pc=0) :
    execute reserveProgram 4 s=some (run reserveAssignments s) ∧
      Halted reserveProgram (run reserveAssignments s) := by
  obtain ⟨hRun,hHalt,hPc⟩:=program_correct reserveAssignments s hpc
  exact ⟨hRun,hHalt⟩

theorem output_execute (s : MachineState) (hpc : s.pc=0) :
    execute outputProgram 4 s=some (run outputAssignments s) ∧
      Halted outputProgram (run outputAssignments s) := by
  obtain ⟨hRun,hHalt,hPc⟩:=program_correct outputAssignments s hpc
  exact ⟨hRun,hHalt⟩

end NLARootStableOutput
end
