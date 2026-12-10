module

public import SpectralRegularisation.Implementation.RootAssemblyQRExecutedDensePrefixWork
public import SpectralRegularisation.Implementation.RootBatchQRAppendCommittedColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 65000
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence NLARealRegisterFrames

theorem matched_step_protected_ports {a f:MachineState} {t:ℕ}
    (run:execute (sequenceProgram computeDenseQRColumn qrReplayColumn) t a=some f):
    f.indices 120002=a.indices 120002 ∧ f.indices 120003=a.indices 120003 ∧ f.indices 120004=a.indices 120004 ∧
    f.indices 114003=a.indices 114003 ∧ f.indices 114352=a.indices 114352 ∧
    f.registers 171226=a.registers 171226 ∧ f.registers 171227=a.registers 171227 ∧
    (∀ (i : ℕ), 178162 ≤ i → f.indices i=a.indices i):=by
  refine ⟨execute_keeps_index _ _ _ _ _ ?_ run,execute_keeps_index _ _ _ _ _ ?_ run,
    execute_keeps_index _ _ _ _ _ ?_ run,execute_keeps_index _ _ _ _ _ ?_ run,execute_keeps_index _ _ _ _ _ ?_ run,
    execute_keeps_real _ _ _ _ _ ?_ run,execute_keeps_real _ _ _ _ _ ?_ run,
    execute_keeps_large_indices _ _ _ _ _ ?_ run⟩
  all_goals first | (unfold programKeepsIndex; decide +kernel) | (unfold programKeepsReal; decide +kernel) | (unfold programIndexWritesBelow; decide +kernel)
end NLARootMixedQR
end
