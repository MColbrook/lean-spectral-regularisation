module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCachePairWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredMomentSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 36000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
theorem both_grams_keep_tree_depths {t:ℕ} {s f:MachineState} (go:execute bothRetainedGrams t s=some f):
    f.indices 185151=s.indices 185151 ∧ (∀ i:ℕ, 186240 ≤ i → f.indices i=s.indices i):=by
  refine ⟨execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) go,
    execute_keeps_large_indices _ _ _ _ _ (by unfold programIndexWritesBelow;decide +kernel) go⟩
end NLARootBatch.MomentConstruction
end
