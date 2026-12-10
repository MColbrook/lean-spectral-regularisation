module

public import SpectralRegularisation.Implementation.BrentKungPowerTableProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungPowerTableProgram NLAPolynomialDegree

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b < 10)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (powerTableProgram radix) (args.length+1) s=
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
    (run (initialAssignments radix) s).indices 2700=1 ∧
    (run (initialAssignments radix) s).indices 2701=0 ∧
    (run (initialAssignments radix) s).indices 2703=2*s.indices 2600 ∧
    (run (initialAssignments radix) s).indices 2704=s.indices 2604 ∧
    (run (initialAssignments radix) s).indices 2705=s.indices 2604+2*s.indices 2600 ∧
    (run (initialAssignments radix) s).indices 2706=s.indices 2601+1 ∧
    (run (initialAssignments radix) s).indices 2707=tableWords (s.indices 2600) (s.indices 2601) ∧
    (run (initialAssignments radix) s).indices 2740=
      NLABrentKungModularProductProgram.workspaceEnd radix (s.indices 2600) (s.indices 2605) ∧
    (run (initialAssignments radix) s).indices 0=tableWords (s.indices 2600) (s.indices 2601) ∧
    (run (initialAssignments radix) s).indices 16=s.indices 2604 := by
  simp [initialAssignments,run,applyAssignment,value,destination,tableWords,
    NLABrentKungModularProductProgram.workspaceEnd,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem one_values (s : MachineState) :
    (run oneAssignments s).indices 15=s.indices 2604 := by
  simp [oneAssignments,run,applyAssignment,value,destination]

theorem product_values (s : MachineState) :
    (run productAssignments s).indices 2500=s.indices 2600 ∧
    (run productAssignments s).indices 2501=s.indices 2704 ∧
    (run productAssignments s).indices 2502=s.indices 2602 ∧
    (run productAssignments s).indices 2503=s.indices 2603 ∧
    (run productAssignments s).indices 2504=s.indices 2705 ∧
    (run productAssignments s).indices 2505=s.indices 2605 := by
  simp [productAssignments,run,applyAssignment,value,destination]

theorem advance_values (s : MachineState) :
    (run advanceAssignments s).indices 2701=s.indices 2701+s.indices 2700 ∧
    (run advanceAssignments s).indices 2704=s.indices 2705 ∧
    (run advanceAssignments s).indices 2705=s.indices 2705+s.indices 2703 := by
  simp [advanceAssignments,run,applyAssignment,value,destination]

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 0=s.indices 2600 ∧
    (run returnAssignments s).indices 1=s.indices 2706 ∧
    (run returnAssignments s).indices 16=s.indices 2604 ∧
    (run returnAssignments s).indices 17=s.indices 2704 := by
  simp [returnAssignments,run,applyAssignment,value,destination]

def oneState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update s.registers 0 1
    memory := Function.update s.memory (s.indices 15) 1}

theorem one_execute (s : MachineState) (hpc : s.pc=0) :
    execute oneProgram 2 s=some (oneState s) := by
  simp [execute,step,oneProgram,oneState,hpc]

theorem one_halted (s : MachineState) : Halted oneProgram (oneState s) := rfl

theorem one_memory_outside (s : MachineState) (x : ℕ) (hx : x≠s.indices 15) :
    (oneState s).memory x=s.memory x := by
  simp [oneState,Function.update_of_ne hx]

theorem one_row (e base : ℕ) (s : MachineState) (he : 0<e)
    (hBase : s.indices 15=base)
    (hZero : ∀ i<e,readComplex s.memory base i=0) :
    ∀ i<e,readComplex (oneState s).memory base i=(1 : Polynomial ℂ).coeff i := by
  intro i hi
  have hRe := congrArg Complex.re (hZero i hi)
  have hIm := congrArg Complex.im (hZero i hi)
  change s.memory (base+2*i)=0 at hRe
  change s.memory (base+2*i+1)=0 at hIm
  by_cases hI : i=0
  · subst i
    apply Complex.ext <;>
      simp [readComplex,oneState,hBase,hIm]
  · have hA : base+2*i≠base := by omega
    have hB : base+2*i+1≠base := by omega
    rw [Polynomial.coeff_one]
    simp only [hI,ite_false]
    apply Complex.ext <;>
      simp [readComplex,oneState,hBase,Function.update_of_ne,hA,hB,hRe,hIm,hI]

end NLABrentKungPowerTableSetup
