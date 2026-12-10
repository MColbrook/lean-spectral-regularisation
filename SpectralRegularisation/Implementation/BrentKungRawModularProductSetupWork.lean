module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungRawModularProductProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b < 9)
 (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
 (hpc : s.pc=address radix b) :
 execute (rawProductProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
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
theorem geometry_values (radix : ℕ) (s : MachineState) :
 (run (geometryAssignments radix) s).indices 24104=s.indices 24006+2*s.indices 24000 ∧
 (run (geometryAssignments radix) s).indices 24105=s.indices 24006+4*s.indices 24000 ∧
 (run (geometryAssignments radix) s).indices 24106=s.indices 24000+1 ∧
 (run (geometryAssignments radix) s).indices 24107=s.indices 24001+s.indices 24002+(s.indices 24000+1) ∧
 (run (geometryAssignments radix) s).indices 24109=s.indices 24006+4*s.indices 24000+
   (134*radix+24)*(s.indices 24001+s.indices 24002+(s.indices 24000+1)) ∧
 (run (geometryAssignments radix) s).indices 24110=s.indices 24006+4*s.indices 24000+
   (134*radix+24)*(s.indices 24001+s.indices 24002+(s.indices 24000+1))+(335*radix+52)*s.indices 24000 := by
 simp [geometryAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem left_values (s : MachineState) :
 (run leftAssignments s).indices 2300=s.indices 24001 ∧
 (run leftAssignments s).indices 2301=s.indices 24106 ∧
 (run leftAssignments s).indices 2302=s.indices 24003 ∧
 (run leftAssignments s).indices 2303=s.indices 24005 ∧
 (run leftAssignments s).indices 2304=s.indices 24105 ∧
 (run leftAssignments s).indices 2305=s.indices 24000 ∧
 (run leftAssignments s).indices 2306=s.indices 24006 := by
 simp [leftAssignments,run,applyAssignment,value,destination]

theorem right_values (s : MachineState) :
 (run rightAssignments s).indices 2300=s.indices 24002 ∧
 (run rightAssignments s).indices 2301=s.indices 24106 ∧
 (run rightAssignments s).indices 2302=s.indices 24004 ∧
 (run rightAssignments s).indices 2303=s.indices 24005 ∧
 (run rightAssignments s).indices 2304=s.indices 24105 ∧
 (run rightAssignments s).indices 2305=s.indices 24000 ∧
 (run rightAssignments s).indices 2306=s.indices 24104 := by
 simp [rightAssignments,run,applyAssignment,value,destination]

theorem product_values (s : MachineState) :
 (run productAssignments s).indices 2500=s.indices 24000 ∧
 (run productAssignments s).indices 2501=s.indices 24006 ∧
 (run productAssignments s).indices 2502=s.indices 24104 ∧
 (run productAssignments s).indices 2503=s.indices 24005 ∧
 (run productAssignments s).indices 2504=s.indices 24006 ∧
 (run productAssignments s).indices 2505=s.indices 24109 := by
 simp [productAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
 (run returnAssignments s).indices 0=s.indices 24000 ∧
 (run returnAssignments s).indices 16=s.indices 24006 ∧
 (run returnAssignments s).indices 17=s.indices 24110 := by
 simp [returnAssignments,run,applyAssignment,value,destination]

end NLABrentKungRawModularProductSetup
