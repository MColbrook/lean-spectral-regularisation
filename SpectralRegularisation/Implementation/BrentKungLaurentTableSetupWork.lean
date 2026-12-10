module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungLaurentTableProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (rowTableProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (radix b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared radix b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc := 0} r hOut

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_values (radix : ℕ) (s : MachineState) :
    (run (initialAssignments radix) s).indices 3130=0 ∧
    (run (initialAssignments radix) s).indices 3131=1 ∧
    (run (initialAssignments radix) s).indices 3133=2*s.indices 3100 ∧
    (run (initialAssignments radix) s).indices 3134=s.indices 3102 ∧
    (run (initialAssignments radix) s).indices 3135=s.indices 3104 ∧
    (run (initialAssignments radix) s).indices 3140=
      NLABrentKungRawLaurentRowArena.arenaEnd radix (s.indices 3100) (s.indices 3105) := by
  simp [initialAssignments,run,applyAssignment,value,destination,
    NLABrentKungRawLaurentRowArena.arenaEnd,Nat.mul_comm]

theorem row_values (s : MachineState) :
    (run rowAssignments s).indices 3000=s.indices 3100 ∧
    (run rowAssignments s).indices 3001=s.indices 3134 ∧
    (run rowAssignments s).indices 3002=s.indices 3103 ∧
    (run rowAssignments s).indices 3003=s.indices 3135 ∧
    (run rowAssignments s).indices 3004=s.indices 3105 := by
  simp [rowAssignments,run,applyAssignment,value,destination]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 3130=s.indices 3130+s.indices 3131 ∧
    (run advanceAssignments s).indices 3134=s.indices 3134+s.indices 3133 ∧
    (run advanceAssignments s).indices 3135=s.indices 3135+s.indices 3133 := by
  simp [advanceAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 0=s.indices 3100 ∧
    (run returnAssignments s).indices 1=s.indices 3101 ∧
    (run returnAssignments s).indices 16=s.indices 3104 ∧
    (run returnAssignments s).indices 17=s.indices 3140 := by
  simp [returnAssignments,run,applyAssignment,value,destination]

end NLABrentKungLaurentTableSetup
