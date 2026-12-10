module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
/-- The precision comparison treats the empty QR factor as a fresh bank. -/
def qrPrecisionGuard (body : Program):Program:=[
  .indexLiteral 178207 208 1,.indexMul 178208 178207 178103 2,.indexLiteral 178209 1 3,
  .indexBranchLT 178101 178209 6 4,.indexBranchLT 178208 178102 6 5,.indexBranchLT 178102 178208 6 (6+body.length)]
def qrPrecisionDispatch (body : Program):Program:=embedProgram (qrPrecisionGuard body) body [.halt] .halt
def qrCheckedPrecision (a : MachineState):MachineState:=
  {a with pc:=0,indices:=Function.update (Function.update (Function.update a.indices 178207 208) 178208 (208*a.indices 178103)) 178209 1}
def qrNeedRebuild (a : MachineState):Prop:=a.indices 178101=0 ∨ 208*a.indices 178103≠a.indices 178102

theorem qr_guard_reads (body : Program) (s : MachineState) (pc : s.pc=0) :
    execute (qrPrecisionDispatch body) 3 s=some {qrCheckedPrecision s with pc:=3}:=by
  have e0 : (qrPrecisionDispatch body)[0]?=some (.indexLiteral 178207 208 1):=rfl
  have e1 : (qrPrecisionDispatch body)[1]?=some (.indexMul 178208 178207 178103 2):=rfl
  have e2 : (qrPrecisionDispatch body)[2]?=some (.indexLiteral 178209 1 3):=rfl
  simp [execute,step,pc,e0,e1,e2,qrCheckedPrecision]

theorem qr_guard_paths (body : Program) (s : MachineState) (pc : s.pc=0) :
    (qrNeedRebuild s → ∃ t,t≤6 ∧ execute (qrPrecisionDispatch body) t s=some (relocateState 6 (qrCheckedPrecision s))) ∧
    (¬qrNeedRebuild s → execute (qrPrecisionDispatch body) 6 s=some {qrCheckedPrecision s with pc:=6+body.length} ∧
      Halted (qrPrecisionDispatch body) {qrCheckedPrecision s with pc:=6+body.length}):=by
  have start:=qr_guard_reads body s pc
  have e3 : (qrPrecisionDispatch body)[3]?=some (.indexBranchLT 178101 178209 6 4):=rfl
  have e4 : (qrPrecisionDispatch body)[4]?=some (.indexBranchLT 178208 178102 6 5):=rfl
  have e5 : (qrPrecisionDispatch body)[5]?=some (.indexBranchLT 178102 178208 6 (6+body.length)):=rfl
  have atEnd:=instruction_at_prefix ((qrPrecisionGuard body)++body.map (relocateInstruction 6 .halt)) [] .halt
  have halt : Halted (qrPrecisionDispatch body) {qrCheckedPrecision s with pc:=6+body.length}:=by
    simpa only [Halted,qrPrecisionDispatch,embedProgram,qrPrecisionGuard,List.length_append,List.length_map,List.length_cons,
      List.length_nil,zero_add,List.append_assoc,List.append_nil] using atEnd
  constructor
  · intro must;by_cases zero : s.indices 178101=0
    · refine ⟨3+1,by decide,?_⟩;rw [execute_add,start,Option.bind_some]
      simp [execute,step,e3,qrCheckedPrecision,zero,relocateState]
    · have pos : ¬s.indices 178101<1:=by omega
      have ne : 208*s.indices 178103≠s.indices 178102:=must.resolve_left zero
      by_cases down : 208*s.indices 178103<s.indices 178102
      · refine ⟨3+2,by decide,?_⟩;rw [execute_add,start,Option.bind_some]
        simp [execute,step,e3,e4,qrCheckedPrecision,pos,down,relocateState]
      · have up : s.indices 178102<208*s.indices 178103:=by omega
        refine ⟨3+3,by decide,?_⟩;rw [execute_add,start,Option.bind_some]
        simp [execute,step,e3,e4,e5,qrCheckedPrecision,pos,down,up,relocateState]
  · intro same
    have pos : ¬s.indices 178101<1:=by unfold qrNeedRebuild at same;omega
    have eq : 208*s.indices 178103=s.indices 178102:=by unfold qrNeedRebuild at same;omega
    refine ⟨?_,halt⟩
    change execute _ (3+3) _=_
    rw [execute_add,start,Option.bind_some]
    simp [execute,step,e3,e4,e5,qrCheckedPrecision,pos,eq]
end NLARootBatch.Packed
end
