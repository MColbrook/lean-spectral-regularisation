module

public import SpectralRegularisation.Implementation.RootBatchQRRouteFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrRepeatArgs : List Assignment:=[.literal 178099 0,.add 178153 178151 178099,.add 178154 178152 178099,
  .add 178155 178121 178099,.add 178120 178152 178099]
theorem qr_repeat_ports (a : MachineState) :
    (run qrRepeatArgs a).indices 178153=a.indices 178151 ∧ (run qrRepeatArgs a).indices 178154=a.indices 178152 ∧
    (run qrRepeatArgs a).indices 178155=a.indices 178121 ∧ (run qrRepeatArgs a).indices 178120=a.indices 178152 ∧
    (run qrRepeatArgs a).indices 31=a.indices 31 ∧
    ∀ k,k≠178099 → k≠178120 → k≠178153 → k≠178154 → k≠178155 → (run qrRepeatArgs a).indices k=a.indices k:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | solve | simp [qrRepeatArgs,run,applyAssignment,destination,value]
    | intro k h1 h2 h3 h4 h5;simp [qrRepeatArgs,run,applyAssignment,destination,value,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5]
theorem qr_repeat_frame (a : MachineState) : QRTableFrame a (qrRouteState qrRepeatArgs a):=by
  obtain ⟨_,_,_,_,cap,ix⟩:=qr_repeat_ports a
  exact ⟨cap.ge,fun x _=>congrFun (run_memory qrRepeatArgs a) x,
    fun k h lt n1 _=>ix k (by omega) n1 (by omega) (by omega) (by omega),fun k _=>congrFun (run_reals qrRepeatArgs a) k⟩
end NLARootBatch.Packed
end
