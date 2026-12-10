module

public import SpectralRegularisation.Implementation.BrentKungModularPowerProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungModularPowerProgram NLAPolynomialDegree

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b < 21)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (powerProgram radix) (args.length+1) s=
      some (prepared radix b next args s) := by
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

theorem prepared_pc (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).pc=address radix next := rfl

theorem prepared_index (radix b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared radix b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc := 0} r hOut

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_values (radix : ℕ) (s : MachineState) :
 (run (initialAssignments radix) s).indices 7=0 ∧
 (run (initialAssignments radix) s).indices 22010=1 ∧
 (run (initialAssignments radix) s).indices 22012=2*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 22013=s.indices 22004 ∧
 (run (initialAssignments radix) s).indices 22014=s.indices 22004+2*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 22015=s.indices 22004+4*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 22016=s.indices 22004+6*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 22017=s.indices 22001 ∧
 (run (initialAssignments radix) s).indices 22018=
    s.indices 22004+6*s.indices 22000+(335*radix+52)*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 0=2*s.indices 22000 ∧
 (run (initialAssignments radix) s).indices 15=s.indices 22002 ∧
 (run (initialAssignments radix) s).indices 16=s.indices 22004+2*s.indices 22000 := by
 simp [initialAssignments,run,applyAssignment,value,destination,Nat.mul_comm]
 ; omega

theorem zero_values (s : MachineState) :
 (run zeroAssignments s).indices 0=s.indices 22012 ∧
 (run zeroAssignments s).indices 16=s.indices 22013 := by
 simp [zeroAssignments,run,applyAssignment,value,destination]
theorem one_values (s : MachineState) :
 (run oneAssignments s).indices 15=s.indices 22013 := by
 simp [oneAssignments,run,applyAssignment,value,destination]
theorem quotient_values (s : MachineState) :
 (run quotientAssignments s).indices 64=s.indices 22017 := by
 simp [quotientAssignments,run,applyAssignment,value,destination]
theorem candidate_values (s : MachineState) :
 (run candidateAssignments s).indices 22019=s.indices 66 ∧
 (run candidateAssignments s).indices 22020=s.indices 69 ∧
 (run candidateAssignments s).indices 2500=s.indices 22000 ∧
 (run candidateAssignments s).indices 2501=s.indices 22013 ∧
 (run candidateAssignments s).indices 2502=s.indices 22014 ∧
 (run candidateAssignments s).indices 2503=s.indices 22003 ∧
 (run candidateAssignments s).indices 2504=s.indices 22015 ∧
 (run candidateAssignments s).indices 2505=s.indices 22016 := by
 simp [candidateAssignments,run,applyAssignment,value,destination]
theorem accumulator_values (s : MachineState) :
 (run accumulatorAssignments s).indices 0=s.indices 22012 ∧
 (run accumulatorAssignments s).indices 15=s.indices 22015 ∧
 (run accumulatorAssignments s).indices 16=s.indices 22013 := by
 simp [accumulatorAssignments,run,applyAssignment,value,destination]
theorem square_values (s : MachineState) :
 (run squareAssignments s).indices 2500=s.indices 22000 ∧
 (run squareAssignments s).indices 2501=s.indices 22014 ∧
 (run squareAssignments s).indices 2502=s.indices 22014 ∧
 (run squareAssignments s).indices 2503=s.indices 22003 ∧
 (run squareAssignments s).indices 2504=s.indices 22015 ∧
 (run squareAssignments s).indices 2505=s.indices 22016 := by
 simp [squareAssignments,run,applyAssignment,value,destination]
theorem base_values (s : MachineState) :
 (run baseAssignments s).indices 0=s.indices 22012 ∧
 (run baseAssignments s).indices 15=s.indices 22015 ∧
 (run baseAssignments s).indices 16=s.indices 22014 := by
 simp [baseAssignments,run,applyAssignment,value,destination]
theorem advance_values (s : MachineState) :
 (run advanceAssignments s).indices 22017=s.indices 22019 := by
 simp [advanceAssignments,run,applyAssignment,value,destination]
theorem return_values (s : MachineState) :
 (run returnAssignments s).indices 0=s.indices 22000 ∧
 (run returnAssignments s).indices 16=s.indices 22004 ∧
 (run returnAssignments s).indices 17=s.indices 22018 := by
 simp [returnAssignments,run,applyAssignment,value,destination]

end NLABrentKungModularPowerSetup
