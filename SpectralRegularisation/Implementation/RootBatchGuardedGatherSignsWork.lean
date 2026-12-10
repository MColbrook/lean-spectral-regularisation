module

public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork

@[expose] public section

/-! Enter the gathered sign computation only when the freshly counted
bad labels strictly outnumber the prescribed panel width. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

def gatherStop := 1+gatheredSigns.length
def limitHead : Program := [.indexBranchLT 107700 114013 1 gatherStop]
def conditionalSigns := embedProgram limitHead gatheredSigns [.halt] .halt

theorem skip_signs (s : MachineState) (stop : s.indices 114013≤s.indices 107700) :
    execute conditionalSigns 1 {s with pc:=0}=some {s with pc:=gatherStop} ∧
    Halted conditionalSigns {s with pc:=gatherStop} := by
  constructor
  · simp [execute,step,conditionalSigns,limitHead,embedProgram,Nat.not_lt_of_ge stop]
  · have L : (limitHead++gatheredSigns.map (relocateInstruction limitHead.length .halt)).length=gatherStop:=by
      simp [limitHead,gatherStop];omega
    have hh:=instruction_at_prefix (limitHead++gatheredSigns.map (relocateInstruction limitHead.length .halt)) [] .halt
    rw [L] at hh
    simpa only [Halted,conditionalSigns,embedProgram,List.append_assoc] using hh

theorem enter_signs {s f : MachineState} {t : ℕ} (go : s.indices 107700<s.indices 114013)
    (ex : execute gatheredSigns t {s with pc:=0}=some f) (h : Halted gatheredSigns f) :
    execute conditionalSigns (1+t) {s with pc:=0}=some (relocateState 1 f) ∧ Halted conditionalSigns (relocateState 1 f) := by
  have entry : execute conditionalSigns 1 {s with pc:=0}=some {s with pc:=1}:=by
    simp [execute,step,conditionalSigns,limitHead,embedProgram,go]
  have start : relocateState limitHead.length {s with pc:=0}={s with pc:=1}:=rfl
  constructor
  · rw [execute_add,entry,Option.bind_some]
    have call:=embedProgram_execute limitHead gatheredSigns [.halt] .halt t {s with pc:=0} f ex
    rw [start] at call;exact call
  · exact embedProgram_halt_target limitHead gatheredSigns [.halt] .halt f h

end NLARootBatch.Gather
end
