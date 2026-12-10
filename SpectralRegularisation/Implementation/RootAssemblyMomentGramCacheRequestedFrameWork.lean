module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRequestedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 3600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
def oppositeBank (side:Bool):ℕ:=if side then 178241 else 178111

theorem requested_gram_preserves_sources (left:Bool) {s f:MachineState} {t:ℕ} (run:execute (requestedGram left) t s=some f):
    f.indices (oppositeBank left)=s.indices (oppositeBank left) ∧
    f.indices 185150=s.indices 185150 ∧ f.indices 185151=s.indices 185151 ∧ f.indices 186203=s.indices 186203 ∧
    f.indices 180012=s.indices 180012 ∧ f.indices 180013=s.indices 180013 ∧
    (∀ i:ℕ, 186230 ≤ i → f.indices i=s.indices i):=by
  cases left
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,execute_keeps_large_indices _ _ _ _ _ (by unfold programIndexWritesBelow;decide +kernel) run⟩
  all_goals exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
end NLARootBatch.MomentConstruction
end
