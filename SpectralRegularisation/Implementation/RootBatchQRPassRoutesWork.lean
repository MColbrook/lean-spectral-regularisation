module

public import SpectralRegularisation.Implementation.RootBatchQRTableFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRAddSubtractWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
theorem qr_words_of_prefix {a f : MachineState} (limit base N : ℕ) (span : base+2*N≤limit)
    (old : ∀ x,x<limit → f.memory x=a.memory x) : qrWords f base N=qrWords a base N:=by
  ext i;change complexWord f.memory (base+2*i.val)=complexWord a.memory (base+2*i.val)
  apply Complex.ext <;> apply old <;> omega
def qrPreserved (k : ℕ):Bool:=decide (178100≤k ∧ k≠178120 ∧ k≠178121)
def qrRoute (first : Bool) : List Assignment:=if first then
  [.literal 178099 0,.add 178150 178120 178099]
  else [.literal 178099 0,.add 178151 178121 178099,.add 178120 178121 178099]
def qrResidualArgs : List Assignment:=[.literal 178099 0,.add 178090 178100 178099,
  .add 178091 178150 178099,.add 178092 178121 178099,.add 178152 31 178099]
theorem route_before (a : MachineState) :
    (run (qrRoute true) a).indices 178150=a.indices 178120 ∧ (run (qrRoute true) a).indices 178120=a.indices 178120 ∧
    (run (qrRoute true) a).indices 31=a.indices 31 ∧
    (∀ k,k≠178150 → k≠178099 → (run (qrRoute true) a).indices k=a.indices k):=by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | solve | simp [qrRoute,run,applyAssignment,destination,value]
    | intro k h1 h2;simp [qrRoute,run,applyAssignment,destination,value,Function.update_of_ne h1,Function.update_of_ne h2]
theorem route_between (a : MachineState) :
    (run (qrRoute false) a).indices 178151=a.indices 178121 ∧ (run (qrRoute false) a).indices 178120=a.indices 178121 ∧
    (run (qrRoute false) a).indices 31=a.indices 31 ∧
    (∀ k,k≠178120 → k≠178151 → k≠178099 → (run (qrRoute false) a).indices k=a.indices k):=by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | solve | simp [qrRoute,run,applyAssignment,destination,value]
    | intro k h1 h2 h3;simp [qrRoute,run,applyAssignment,destination,value,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
theorem route_residual (a : MachineState) :
    (run qrResidualArgs a).indices 178090=a.indices 178100 ∧
    (run qrResidualArgs a).indices 178091=a.indices 178150 ∧ (run qrResidualArgs a).indices 178092=a.indices 178121 ∧
    (run qrResidualArgs a).indices 178152=a.indices 31 ∧ (run qrResidualArgs a).indices 31=a.indices 31 ∧
    (∀ k,178100≤k → k≠178152 → (run qrResidualArgs a).indices k=a.indices k):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | solve | simp [qrResidualArgs,run,applyAssignment,destination,value]
    | intro k hi ne;have q : k≠178099:=by omega
      have p : k≠178090:=by omega
      have r : k≠178091:=by omega
      have t : k≠178092:=by omega
      simp [qrResidualArgs,run,applyAssignment,destination,value,Function.update_of_ne ne,Function.update_of_ne q,Function.update_of_ne p,Function.update_of_ne r,Function.update_of_ne t]
end NLARootBatch.Packed
end
