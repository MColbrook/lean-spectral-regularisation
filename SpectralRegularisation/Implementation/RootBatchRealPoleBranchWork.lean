module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork

@[expose] public section
/- Adapt the relocated high/low program layout of RootBatchCountDispatchWork to the real squared-distance comparison. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def poleHeader (high : Program) : Program :=
  [.branchLT 12 13 1 (1+high.length)]

def polePrefix (high : Program) : Program :=
  poleHeader high ++ high.map (relocateInstruction 1 .halt)

def poleDispatch (high low : Program) : Program :=
  embedProgram (polePrefix high) low [] .halt

theorem pole_branch_tiny_view (high low : Program) :
    poleDispatch high low=embedProgram (poleHeader high) high
      (low.map (relocateInstruction (polePrefix high).length .halt)) .halt := by
  simp [poleDispatch,embedProgram,polePrefix,poleHeader]

theorem pole_branch_tiny (high low : Program) (s f : MachineState) (u : ℕ) (pc : s.pc=0)
    (many : s.registers 12<s.registers 13)
    (ex : execute high u {s with pc:=0}=some f) (h : Halted high f) :
    execute (poleDispatch high low) (1+u) s=some (relocateState 1 f) ∧ Halted (poleDispatch high low) (relocateState 1 f) := by
  have first : execute (poleDispatch high low) 1 s=some (relocateState 1 {s with pc:=0}):=by
    simp [execute,step,poleDispatch,polePrefix,poleHeader,embedProgram,pc,many,relocateState]
  let rest:=low.map (relocateInstruction (polePrefix high).length .halt)
  have tail:=embedProgram_execute (poleHeader high) high rest .halt u {s with pc:=0} f ex
  have stop:=embedProgram_halt_target (poleHeader high) high rest .halt f h
  constructor
  · rw [execute_add,first,Option.bind_some,pole_branch_tiny_view];exact tail
  · rw [pole_branch_tiny_view];exact stop

theorem pole_branch_far (high low : Program) (s f : MachineState) (u : ℕ) (pc : s.pc=0)
    (few : s.registers 13≤s.registers 12)
    (ex : execute low u {s with pc:=0}=some f) (h : Halted low f) :
    execute (poleDispatch high low) (1+u) s=some (relocateState (polePrefix high).length f) ∧
      Halted (poleDispatch high low) (relocateState (polePrefix high).length f) := by
  have first : execute (poleDispatch high low) 1 s=some (relocateState (polePrefix high).length {s with pc:=0}):=by
    simp [execute,step,poleDispatch,polePrefix,poleHeader,embedProgram,pc,not_lt.mpr few,relocateState,Nat.add_comm 1 high.length]
  have next:=embedProgram_execute (polePrefix high) low [] .halt u {s with pc:=0} f ex
  have stop:=embedProgram_halt_target (polePrefix high) low [] .halt f h
  exact ⟨by rw [execute_add,first,Option.bind_some];exact next,stop⟩



end NLARootBatch.Packed
end
