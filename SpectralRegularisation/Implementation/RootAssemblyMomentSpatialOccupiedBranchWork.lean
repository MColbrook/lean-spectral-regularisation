module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def spatialBranchHead (body:Program):Program:=[.indexBranchLT 190528 190510 1 (1+body.length)]
def spatialBranch (body:Program):Program:=embedProgram (spatialBranchHead body) body [.halt]
  (.indexBranchLT 0 0 (1+body.length) (1+body.length))

theorem spatial_branch_end (body:Program)(a:MachineState):Halted (spatialBranch body) {a with pc:=1+body.length}:=by
  have h:=instruction_at_prefix ((spatialBranchHead body)++body.map (relocateInstruction 1
    (.indexBranchLT 0 0 (1+body.length) (1+body.length)))) [] .halt
  simpa only [Halted,spatialBranch,spatialBranchHead,embedProgram,List.length_append,List.length_map,List.length_cons,
    List.length_nil,zero_add,List.append_assoc,List.append_nil] using h

theorem spatial_branch_false (body:Program)(a:MachineState)(pc:a.pc=0)(off:a.indices 190510=0):
    execute (spatialBranch body) 1 a=some {a with pc:=1+body.length} ∧ Halted (spatialBranch body) {a with pc:=1+body.length}:=by
  have first:(spatialBranch body)[0]?=some (.indexBranchLT 190528 190510 1 (1+body.length)):=rfl
  exact ⟨by simp [execute,step,pc,first,off],spatial_branch_end body a⟩

theorem spatial_branch_true (body:Program)(a f:MachineState)(t:ℕ)(pc:a.pc=0)(one:a.indices 190510=1)(zero:a.indices 190528=0)
    (run:execute body t a=some f)(hh:Halted body f):
    execute (spatialBranch body) (1+t+1) a=some {f with pc:=1+body.length} ∧ Halted (spatialBranch body) {f with pc:=1+body.length}:=by
  have first:(spatialBranch body)[0]?=some (.indexBranchLT 190528 190510 1 (1+body.length)):=rfl
  have begin:execute (spatialBranch body) 1 a=some (relocateState 1 a):=by simp [execute,step,pc,first,one,zero,relocateState]
  have part:=embedProgram_execute (spatialBranchHead body) body [.halt] (.indexBranchLT 0 0 (1+body.length) (1+body.length)) t a f run
  change execute (spatialBranch body) t (relocateState 1 a)=some (relocateState 1 f) at part
  have endp:=embedProgram_halt_target (spatialBranchHead body) body [.halt] (.indexBranchLT 0 0 (1+body.length) (1+body.length)) f hh
  change (spatialBranch body)[1+f.pc]?=some (.indexBranchLT 0 0 (1+body.length) (1+body.length)) at endp
  have last:execute (spatialBranch body) 1 (relocateState 1 f)=some {f with pc:=1+body.length}:=by simp [execute,step,relocateState,endp]
  exact ⟨by rw [execute_add,execute_add,begin,Option.bind_some,part,Option.bind_some,last],spatial_branch_end body f⟩
end NLARootBatch.MomentConstruction
end
