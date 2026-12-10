module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungCommonZeroProgram

structure Inputs (NF e fbase dbase B : ℕ) (s : MachineState) : Prop where
  numerator_count : s.indices 28000=NF
  numerator : s.indices 28001=fbase
  degree : s.indices 28002=e
  divisor : s.indices 28003=dbase
  arena : s.indices 28004=B

theorem setup_execution (power stage next : ℕ) (args : List Assignment)
    (hb : stage < 6) (hBlock : block power stage=call power stage next (program args))
    (s : MachineState) (hpc : s.pc=address power stage) :
    execute (commonZeroProgram power) (args.length+1) s=some (prepared power stage next args s) := by
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call power stage next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (power stage next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared power stage next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (power stage next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared power stage next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (power stage next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ x∈args,r≠destination x) : (prepared power stage next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

def reductionArena (e B : ℕ) : ℕ := B+2*e

def gcdArena (power NF e B : ℕ) : ℕ := reductionArena e B+(134*(2^power)+24)*(NF+e+1)

theorem inputs_of_frame (NF e fbase dbase B : ℕ) (s t : MachineState)
    (h : Inputs NF e fbase dbase B s)
    (hFrame : ∀ i,28000 ≤ i → i ≤ 28004 → t.indices i=s.indices i) :
    Inputs NF e fbase dbase B t := by
  exact ⟨(hFrame _ (by decide) (by decide)).trans h.numerator_count,
    (hFrame _ (by decide) (by decide)).trans h.numerator,
    (hFrame _ (by decide) (by decide)).trans h.degree,
    (hFrame _ (by decide) (by decide)).trans h.divisor,
    (hFrame _ (by decide) (by decide)).trans h.arena⟩

theorem reduction_values (power NF e fbase dbase B : ℕ) (s : MachineState)
    (h : Inputs NF e fbase dbase B s) :
    (run (reductionAssignments power) s).indices 2300=NF ∧
    (run (reductionAssignments power) s).indices 2301=e+1 ∧
    (run (reductionAssignments power) s).indices 2302=fbase ∧
    (run (reductionAssignments power) s).indices 2303=dbase ∧
    (run (reductionAssignments power) s).indices 2304=reductionArena e B ∧
    (run (reductionAssignments power) s).indices 2305=e ∧
    (run (reductionAssignments power) s).indices 2306=B ∧
    (run (reductionAssignments power) s).indices 28102=e+1 ∧
    (run (reductionAssignments power) s).indices 28104=gcdArena power NF e B := by
  simp [reductionAssignments,run,applyAssignment,value,destination,h.numerator_count,h.numerator,
    h.degree,h.divisor,h.arena,reductionArena,gcdArena,Nat.add_assoc,Nat.mul_comm]

theorem node_workspace_before (power NF e B : ℕ) :
    NLAPolynomialRemainderNodeCalls.workspaceEnd (2^power) NF (reductionArena e B) e ≤
      gcdArena power NF e B := by
  simpa only [gcdArena,Nat.add_assoc] using
    NLAPolynomialRemainderNodeBounds.workspaceEnd_le (2^power) NF (reductionArena e B)
      e (e+1) (NF+(e+1)) (by omega) (by omega) le_rfl

theorem ordered_buffers (power NF e B : ℕ) :
    B+2*e=reductionArena e B ∧ reductionArena e B≤gcdArena power NF e B := by
  dsimp [reductionArena,gcdArena]
  omega

theorem flag_execute (s : MachineState) (hpc : s.pc=0) :
    execute flagProgram 3 s=some (flagResult s) := by
  by_cases h : 1<s.indices 0
  · simp [execute,step,flagProgram,flagResult,hpc,h]
  · simp [execute,step,flagProgram,flagResult,hpc,h]

theorem flag_halted (s : MachineState) : Halted flagProgram (flagResult s) := rfl

theorem flag_indices (s : MachineState) (i : ℕ) (hi : i≠28090) (hj : i≠28191) :
    (flagResult s).indices i=s.indices i := by
  simp only [flagResult,Function.update_of_ne hi,Function.update_of_ne hj]

end NLABrentKungCommonZeroSetup
end
