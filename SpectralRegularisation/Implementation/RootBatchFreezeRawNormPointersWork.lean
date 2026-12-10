module

public import SpectralRegularisation.Implementation.RootBatchMomentCountCoefficientFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def freezeNormPointers:List Assignment:=[.literal 184240 0,.literal 184241 2,.literal 184242 4,.add 177003 0 184240,.add 184207 31 184240,.mul 184243 0 184241,
  .add 184208 31 184243,.mul 184243 1 184242,.add 184208 184208 184243,.add 184208 184208 184241,.add 184246 113707 184240]
def resetCountNodes:List Assignment:=[.literal 184240 0,.add 114001 184246 184240]
theorem freeze_norm_pointer_values (a:MachineState):
    let f:=run freezeNormPointers a
    f.indices 177003=a.indices 0 ∧ f.indices 184207=a.indices 31 ∧ f.indices 184208=a.indices 31+2*a.indices 0+4*a.indices 1+2 ∧
    f.indices 184246=a.indices 113707 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    ∀ k,k<177003 → f.indices k=a.indices k:=by
  intro f;refine ⟨?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
    | solve | simp [f,freezeNormPointers,run,applyAssignment,destination,value,Nat.mul_comm]
    | intro k low;simp only [f,freezeNormPointers,run,applyAssignment,destination,value];repeat rw [Function.update_of_ne (by omega)]
theorem norm_ports_through_count {a f:MachineState} {t:ℕ} (go:execute momentCountProgram t a=some f):
    ∀ k,k∈[177003,184207,184208,184246,113711,113712] → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Gather
end
