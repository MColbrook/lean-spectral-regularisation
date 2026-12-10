module

public import SpectralRegularisation.Implementation.RootAssemblyMixedReferenceGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.ExitDispatch
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

/-- Rank test adapted from the checked MixedReference.branch_high/branch_low assembler. -/
def branchHeader (high : Program) : Program :=
  [.indexBranchLT 130802 107710 1 (1+high.length)]

def branchPrefix (high : Program) : Program :=
  branchHeader high ++ high.map (relocateInstruction 1 .halt)

def branchProgram (high low : Program) : Program :=
  embedProgram (branchPrefix high) low [] .halt

theorem branch_high_view (high low : Program) :
    branchProgram high low=embedProgram (branchHeader high) high
      (low.map (relocateInstruction (branchPrefix high).length .halt)) .halt := by
  simp [branchProgram,embedProgram,branchPrefix,branchHeader]

theorem branch_high (high low : Program) (s f : MachineState) (u : ℕ) (pc : s.pc=0)
    (many : s.indices 130802<s.indices 107710)
    (ex : execute high u {s with pc:=0}=some f) (h : Halted high f) :
    execute (branchProgram high low) (1+u) s=some (relocateState 1 f) ∧ Halted (branchProgram high low) (relocateState 1 f) := by
  have first : execute (branchProgram high low) 1 s=some (relocateState 1 {s with pc:=0}):=by
    simp [execute,step,branchProgram,branchPrefix,branchHeader,embedProgram,pc,many,relocateState]
  let rest:=low.map (relocateInstruction (branchPrefix high).length .halt)
  have tail:=embedProgram_execute (branchHeader high) high rest .halt u {s with pc:=0} f ex
  have stop:=embedProgram_halt_target (branchHeader high) high rest .halt f h
  constructor
  · rw [execute_add,first,Option.bind_some,branch_high_view];exact tail
  · rw [branch_high_view];exact stop

theorem branch_low (high low : Program) (s f : MachineState) (u : ℕ) (pc : s.pc=0)
    (few : s.indices 107710≤s.indices 130802)
    (ex : execute low u {s with pc:=0}=some f) (h : Halted low f) :
    execute (branchProgram high low) (1+u) s=some (relocateState (branchPrefix high).length f) ∧
      Halted (branchProgram high low) (relocateState (branchPrefix high).length f) := by
  have first : execute (branchProgram high low) 1 s=some (relocateState (branchPrefix high).length {s with pc:=0}):=by
    simp [execute,step,branchProgram,branchPrefix,branchHeader,embedProgram,pc,not_lt.mpr few,relocateState,Nat.add_comm 1 high.length]
  have next:=embedProgram_execute (branchPrefix high) low [] .halt u {s with pc:=0} f ex
  have stop:=embedProgram_halt_target (branchPrefix high) low [] .halt f h
  exact ⟨by rw [execute_add,first,Option.bind_some];exact next,stop⟩




end NLARootBatch.Log.ExitDispatch
end
