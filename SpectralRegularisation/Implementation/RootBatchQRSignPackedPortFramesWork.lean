module

public import SpectralRegularisation.Implementation.RootBatchComplexMatrixTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

theorem sign_pack_preserves_inputs {a f : MachineState} {t : ℕ} (ex : execute buildBothPlanes t a=some f) :
    f.indices 132852=a.indices 132852 ∧ f.indices 132853=a.indices 132853 ∧ f.indices 132702=a.indices 132702 ∧
    ∀ k,132700≤k → f.registers k=a.registers k:=by
  refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
    | apply execute_keeps_large_reals _ _ _ _ _ _ ex;unfold programRealWritesBelow;decide +kernel
end NLARootBatch.Packed
end
