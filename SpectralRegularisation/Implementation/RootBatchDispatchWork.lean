module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallHeaderWork

@[expose] public section

/-! A fixed guard on the actual selector word. Its four instructions
enter any supplied batch subprogram exactly for the value 2 and otherwise
reach the guard's halt without running the subprogram. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation

def batchStop (body : Program) := 4+body.length

def batchHeader (body : Program) : Program := [
  .indexLiteral 130700 2 1,.indexLiteral 130701 3 2,
  .indexBranchLT 120190 130700 (batchStop body) 3,.indexBranchLT 120190 130701 4 (batchStop body)]

def batchGate (body : Program) := embedProgram (batchHeader body) body [.halt] .halt

def gateState (s : MachineState) (pc : ℕ) : MachineState :=
  {s with pc:=pc, indices:=Function.update (Function.update s.indices 130700 2) 130701 3}

theorem gate_index (s : MachineState) (pc i : ℕ) (h0 : i≠130700) (h1 : i≠130701) :
    (gateState s pc).indices i=s.indices i := by simp [gateState,Function.update_of_ne h0,Function.update_of_ne h1]

theorem batch_gate_exec {body : Program} {s f : MachineState} {t : ℕ} (flag : s.indices 120190=2)
    (ex : execute body t (gateState s 0)=some f) (hh : Halted body f) :
    execute (batchGate body) (4+t) {s with pc:=0}=some (relocateState 4 f) ∧
      Halted (batchGate body) (relocateState 4 f) := by
  have entry : execute (batchGate body) 4 {s with pc:=0}=some (gateState s 4) := by
    simp [execute,step,batchGate,batchHeader,embedProgram,gateState,flag]
  have start : relocateState (batchHeader body).length (gateState s 0)=gateState s 4 := rfl
  constructor
  · rw [execute_add,entry,Option.bind_some]
    have call:=embedProgram_execute (batchHeader body) body [.halt] .halt t (gateState s 0) f ex
    rw [start] at call
    exact call
  · exact embedProgram_halt_target (batchHeader body) body [.halt] .halt f hh

theorem batch_gate_skip (body : Program) (s : MachineState) (flag : s.indices 120190≠2) :
    let ticks:=if s.indices 120190<2 then 3 else 4
    execute (batchGate body) ticks {s with pc:=0}=some (gateState s (batchStop body)) ∧
      Halted (batchGate body) (gateState s (batchStop body)) := by
  dsimp only
  constructor
  · by_cases small : s.indices 120190<2
    · simp [small,execute,step,batchGate,batchHeader,embedProgram,gateState]
    · have large : ¬s.indices 120190<3:=by omega
      simp [small,large,execute,step,batchGate,batchHeader,embedProgram,gateState]
  · have L : (batchHeader body++body.map (relocateInstruction (batchHeader body).length .halt)).length=batchStop body := by
      simp [batchHeader,batchStop];omega
    have hh:=instruction_at_prefix (batchHeader body++body.map (relocateInstruction (batchHeader body).length .halt)) [] .halt
    rw [L] at hh
    simpa only [Halted,batchGate,embedProgram,List.append_assoc,gateState] using hh

end NLARootBatch
end
