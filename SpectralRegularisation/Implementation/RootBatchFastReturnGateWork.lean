module

public import SpectralRegularisation.Implementation.RootBatchFastCountLowFrameWork

@[expose] public section

/-! A one-instruction gate reads the same count and allowance that the
batch controller uses. The low-count branch runs the requested adoption
body. The high-count branch stops with both memory and registers intact. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def returnHeader (body : Program) : Program :=
  [.indexBranchLT 107700 114013 (1+body.length) 1]

def returnGate (body : Program) : Program :=
  embedProgram (returnHeader body) body [.halt] .halt

theorem gate_adopts (body : Program) (s f : MachineState) (u : ℕ) (pc : s.pc=0)
    (few : s.indices 114013≤s.indices 107700)
    (ex : execute body u {s with pc:=0}=some f) (h : Halted body f) :
    execute (returnGate body) (1+u) s=some (relocateState 1 f) ∧ Halted (returnGate body) (relocateState 1 f) := by
  have first : execute (returnGate body) 1 s=some (relocateState 1 {s with pc:=0}):=by
    simp [execute,step,returnGate,embedProgram,returnHeader,pc,not_lt.mpr few,relocateState]
  have next:=embedProgram_execute (returnHeader body) body [.halt] .halt u {s with pc:=0} f ex
  have last:=embedProgram_halt_target (returnHeader body) body [.halt] .halt f h
  exact ⟨by rw [execute_add,first,Option.bind_some];exact next,last⟩

theorem gate_repeats (body : Program) (s : MachineState) (pc : s.pc=0)
    (many : s.indices 107700<s.indices 114013) :
    execute (returnGate body) 1 s=some {s with pc:=1+body.length} ∧
      Halted (returnGate body) {s with pc:=1+body.length} := by
  constructor
  · simp [execute,step,returnGate,embedProgram,returnHeader,pc,many]
  · simp [Halted,returnGate,embedProgram,returnHeader,Nat.add_comm 1 body.length]

end NLARootBatch
end
