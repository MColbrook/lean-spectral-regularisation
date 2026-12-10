module

public import SpectralRegularisation.Implementation.BrentKungRawPowerProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungRawPowerProgram NLAPolynomialDegree

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b < 12)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (rawPowerProgram radix) (args.length+1) s=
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

theorem initial_values (s : MachineState) :
 (run initialAssignments s).indices 23102=s.indices 23004+2*s.indices 23000 ∧
 (run initialAssignments s).indices 0=2*s.indices 23000 ∧
 (run initialAssignments s).indices 15=s.indices 23002 ∧
 (run initialAssignments s).indices 16=s.indices 23004 := by
 simp [initialAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem normalization_values (s : MachineState) :
 (run normalizationAssignments s).indices 0=s.indices 23000 ∧
 (run normalizationAssignments s).indices 15=s.indices 23004 := by
 simp [normalizationAssignments,run,applyAssignment,value,destination]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem geometry_values (radix : ℕ) (s : MachineState) :
 (run (geometryAssignments radix) s).indices 7=0 ∧
 (run (geometryAssignments radix) s).indices 23103=s.indices 1 ∧
 (run (geometryAssignments radix) s).indices 23104=s.indices 1+1 ∧
 (run (geometryAssignments radix) s).indices 23105=s.indices 23102+2*s.indices 1 ∧
 (run (geometryAssignments radix) s).indices 23106=s.indices 23000+s.indices 23001+1 ∧
 (run (geometryAssignments radix) s).indices 23108=
   s.indices 23102+2*s.indices 1+(134*radix+24)*(s.indices 23000+s.indices 23001+1) ∧
 (run (geometryAssignments radix) s).indices 23110=
   s.indices 23102+2*s.indices 1+(134*radix+24)*(s.indices 23000+s.indices 23001+1)+
     (335*radix+58)*s.indices 1 := by
 simp [geometryAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem remainder_values (s : MachineState) :
 (run remainderAssignments s).indices 2300=s.indices 23001 ∧
 (run remainderAssignments s).indices 2301=s.indices 23104 ∧
 (run remainderAssignments s).indices 2302=s.indices 23003 ∧
 (run remainderAssignments s).indices 2303=s.indices 23004 ∧
 (run remainderAssignments s).indices 2304=s.indices 23105 ∧
 (run remainderAssignments s).indices 2305=s.indices 23103 ∧
 (run remainderAssignments s).indices 2306=s.indices 23102 := by
 simp [remainderAssignments,run,applyAssignment,value,destination]

theorem power_values (s : MachineState) :
 (run powerAssignments s).indices 22000=s.indices 23103 ∧
 (run powerAssignments s).indices 22001=s.indices 23104 ∧
 (run powerAssignments s).indices 22002=s.indices 23102 ∧
 (run powerAssignments s).indices 22003=s.indices 23004 ∧
 (run powerAssignments s).indices 22004=s.indices 23108 := by
 simp [powerAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
 (run returnAssignments s).indices 0=s.indices 23103 ∧
 (run returnAssignments s).indices 16=s.indices 23108 ∧
 (run returnAssignments s).indices 17=s.indices 23110 ∧
 (run returnAssignments s).indices 18=s.indices 23004 ∧
 (run returnAssignments s).indices 19=s.indices 23104 := by
 simp [returnAssignments,run,applyAssignment,value,destination]

end NLABrentKungRawPowerSetup
