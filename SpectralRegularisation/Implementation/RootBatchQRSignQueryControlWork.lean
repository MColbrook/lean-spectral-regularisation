module

public import SpectralRegularisation.Implementation.RootBatchQRSignGroupSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient NLARealRegisterFrames NLABalancedRecoveryStageSequence

theorem sign_query_control {a f : MachineState} {t : ℕ} (imag : Bool)
    (ex : execute (sequenceProgram (signGroupSetup imag) signedQuery) t a=some f) :
    (∀ k,179000≤k → k≠179019 → f.indices k=a.indices k) ∧
    (∀ k,179000≤k → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31:=by
  constructor
  · intro k lo ne;by_cases hi : 179020≤k
    · apply execute_keeps_large_indices _ _ _ _ _ _ ex <;> first | exact hi | (cases imag <;> unfold programIndexWritesBelow <;> decide +kernel)
    · have endp : k≤179019:=by omega
      apply execute_keeps_index _ _ _ _ _ _ ex
      interval_cases k <;> first | contradiction | (cases imag <;> unfold programKeepsIndex <;> decide +kernel)
  · constructor
    · apply execute_keeps_large_reals _ _ _ _ _ _ ex;cases imag <;> unfold programRealWritesBelow <;> decide +kernel
    · apply execute_keeps_index _ _ _ _ _ _ ex;cases imag <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
