module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheProgramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem gram_cache_staging_frame (left:Bool) {s f:MachineState} {t:ℕ} (go:execute (gramCacheProgram left) t s=some f):
    (∀ i:ℕ, 186216 ≤ i → f.indices i=s.indices i) ∧
    f.indices 185150=s.indices 185150 ∧ f.indices 185151=s.indices 185151 ∧
    f.indices 180012=s.indices 180012 ∧ f.indices 180013=s.indices 180013:=by
  cases left
  all_goals refine ⟨execute_keeps_large_indices _ _ _ _ _ (by unfold programIndexWritesBelow;decide +kernel) go,?_,?_,?_,?_⟩
  all_goals exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) go
end NLARootBatch.MomentConstruction
end
