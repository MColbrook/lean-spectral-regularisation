module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungRawLaurentRowProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (rawRowProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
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

theorem initial_values (s : MachineState) :
    (run initialAssignments s).indices 2800=s.indices 3000 ∧
    (run initialAssignments s).indices 2801=s.indices 3002 ∧
    (run initialAssignments s).indices 2802=s.indices 3004 := by
  simp [initialAssignments,run,applyAssignment,value,destination]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem derivative_values (s : MachineState) :
    (run derivativeAssignments s).indices 3020=s.indices 0 ∧
    (run derivativeAssignments s).indices 3021=s.indices 16 ∧
    (run derivativeAssignments s).indices 3022=s.indices 17 ∧
    (run derivativeAssignments s).indices 3024=s.indices 17+2*s.indices 3000 ∧
    (run derivativeAssignments s).indices 0=s.indices 3000+1 ∧
    (run derivativeAssignments s).indices 15=s.indices 3002 ∧
    (run derivativeAssignments s).indices 16=s.indices 17 := by
  simp [derivativeAssignments,run,applyAssignment,value,destination,two_mul]

theorem row_values (s : MachineState) :
    (run rowAssignments s).indices 2900=s.indices 3000 ∧
    (run rowAssignments s).indices 2901=s.indices 3001 ∧
    (run rowAssignments s).indices 2902=s.indices 3002 ∧
    (run rowAssignments s).indices 2903=s.indices 3022 ∧
    (run rowAssignments s).indices 2904=s.indices 3021 ∧
    (run rowAssignments s).indices 2905=s.indices 3020 ∧
    (run rowAssignments s).indices 2906=s.indices 3003 ∧
    (run rowAssignments s).indices 2907=s.indices 3024 := by
  simp [rowAssignments,run,applyAssignment,value,destination]

theorem workspace_bounds (radix e B : ℕ) :
    B≤derivativeBase radix e B ∧ derivativeBase radix e B≤localWorkspace radix e B ∧
    localWorkspace radix e B≤workspaceEnd radix e B := by
  refine ⟨?_,?_,?_⟩
  · unfold derivativeBase NLABrentKungLaurentPreparationProgram.workspaceEnd
      NLABrentKungLaurentPreparationProgram.reciprocalBase
    omega
  · unfold localWorkspace
    omega
  · unfold workspaceEnd
    rw [NLABrentKungLaurentRowSetup.workspaceEnd_expansion]
    omega

end NLABrentKungRawLaurentRowSetup
