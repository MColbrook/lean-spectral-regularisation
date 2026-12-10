module

public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPreparationSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungLaurentPreparationProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b<6)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (preparationProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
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
    (run initialAssignments s).indices 0=s.indices 2800+1 ∧
    (run initialAssignments s).indices 15=s.indices 2801 ∧
    (run initialAssignments s).indices 16=s.indices 2802 ∧
    (run initialAssignments s).indices 2820=s.indices 2800+1 ∧
    (run initialAssignments s).indices 2821=reciprocalBase (s.indices 2800) (s.indices 2802) := by
  simp [initialAssignments,run,applyAssignment,value,destination,reciprocalBase,Nat.mul_comm]

theorem reciprocal_values (s : MachineState) :
    (run reciprocalAssignments s).indices 1041=s.indices 2820 ∧
    (run reciprocalAssignments s).indices 1042=s.indices 2820 ∧
    (run reciprocalAssignments s).indices 1040=s.indices 2802 ∧
    (run reciprocalAssignments s).indices 1026=s.indices 2821 := by
  simp [reciprocalAssignments,run,applyAssignment,value,destination]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem return_values (radix : ℕ) (s : MachineState) :
    (run (returnAssignments radix) s).indices 0=s.indices 1024 ∧
    (run (returnAssignments radix) s).indices 1=s.indices 2820 ∧
    (run (returnAssignments radix) s).indices 16=s.indices 2821+2*s.indices 1024 ∧
    (run (returnAssignments radix) s).indices 17=s.indices 2821+(10+67*radix)*s.indices 1024 ∧
    (run (returnAssignments radix) s).indices 2824=s.indices 1024 := by
  simp [returnAssignments,run,applyAssignment,value,destination,Nat.mul_comm,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem reverse_support (e : ℕ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) :
    M.reverse.degree<((e+1 : ℕ) : WithBot ℕ) := by
  have hSupport : M.degree<((e+1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self e
  have h := NLANewtonDivisionAlgebra.reflect_support (e+1) M (by omega) hSupport
  simpa only [Polynomial.reverse,hDegree,Nat.add_sub_cancel_right] using h

theorem reverse_prefix (e : ℕ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) :
    NLANewtonReciprocal.truncate (e+1) (Polynomial.reflect ((e+1)-1) M)=M.reverse := by
  have hSupport : M.degree<((e+1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hM.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self e
  rw [NLANewtonReciprocal.truncate_eq_self (e+1) _
    (NLANewtonDivisionAlgebra.reflect_support (e+1) M (by omega) hSupport)]
  simp only [Polynomial.reverse,hDegree,Nat.add_sub_cancel_right]

end NLABrentKungLaurentPreparationSetup
