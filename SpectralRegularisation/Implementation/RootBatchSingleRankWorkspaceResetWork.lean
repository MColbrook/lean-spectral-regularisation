module

public import SpectralRegularisation.Implementation.RootBatchCommitAtMeasuredFrontWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.LaneGuard
def recordWorkspaceAnchor:Program:=[.indexLiteral 194025 0 1,.indexAdd 194050 31 194025 2,.halt]
def resetWorkspaceAnchor:Program:=[.indexLiteral 194025 0 1,.indexAdd 31 194050 194025 2,.halt]
def fromAnchor (s:MachineState)(dst src:ℕ):MachineState:=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 194025 0) dst (s.indices src)}
theorem record_workspace_anchor (s:MachineState):
    execute recordWorkspaceAnchor 2 {s with pc:=0}=some (fromAnchor s 194050 31) ∧
      Halted recordWorkspaceAnchor (fromAnchor s 194050 31) ∧ (fromAnchor s 194050 31).indices 194050=s.indices 31:=by
  simp [execute,step,Halted,recordWorkspaceAnchor,fromAnchor,Function.update_apply]
theorem reset_workspace_anchor (s:MachineState):
    execute resetWorkspaceAnchor 2 {s with pc:=0}=some (fromAnchor s 31 194050) ∧
      Halted resetWorkspaceAnchor (fromAnchor s 31 194050) ∧ (fromAnchor s 31 194050).indices 31=s.indices 194050:=by
  simp [execute,step,Halted,resetWorkspaceAnchor,fromAnchor,Function.update_apply]
def resetAfterAccepted (body:Program):Program:=sequenceProgram (protect body [194050]) resetWorkspaceAnchor
theorem reset_after_accepted_run {body:Program}{a b:MachineState}{t:ℕ}(go:execute body t {a with pc:=0}=some b)(done:Halted body b):
    ∃f,execute (resetAfterAccepted body) (t+10) {a with pc:=0}=some f ∧ Halted (resetAfterAccepted body) f ∧
      f.indices 31=a.indices 194050 ∧ f.indices 194050=a.indices 194050 ∧ f.memory=b.memory ∧
      (∀i,i<220000 → i≠31 → i≠194025 → i≠194050 → f.indices i=b.indices i) ∧
      ∀i,i<220000 → i≠194050 → f.registers i=b.registers i:=by
  obtain ⟨c,ex,hc,mem,ix,re⟩:=protect_many (s:=a) go done [194050] (by intro i hi;simp only [List.mem_singleton] at hi;omega)
  obtain ⟨rr,hr,fc⟩:=reset_workspace_anchor c
  let f:=relocateState (protect body [194050]).length (fromAnchor c 31 194050)
  have anchor:c.indices 194050=a.indices 194050:=by simpa using ix 194050 (by decide)
  have trace:=execute_sequence _ _ _ _ _ _ _ ex hc rr
  refine ⟨f,?_,halted_sequence _ _ _ hr,fc.trans anchor,?_,mem,?_,?_⟩
  · simpa only [resetAfterAccepted,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,Nat.add_assoc] using trace
  · simpa [f,relocateState,fromAnchor] using anchor
  · intro i hi nf nz na
    simpa [f,relocateState,fromAnchor,Function.update_of_ne nf,Function.update_of_ne nz,na] using ix i hi
  · intro i hi na
    simpa [f,relocateState,fromAnchor,na] using re i hi
end NLARootBatch.Log.Pack
end
