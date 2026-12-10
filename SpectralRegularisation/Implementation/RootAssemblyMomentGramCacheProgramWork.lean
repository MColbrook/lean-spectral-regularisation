module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCachePrepareWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheColumnWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheTrailWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheGatherWork
public import SpectralRegularisation.Implementation.RootAssemblyQRColumnLoopCompilerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 40000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLARootMixedQR

def gramCacheProgram (left:Bool):=sequenceProgram (prepareGramBank left)
  (sequenceProgram (program reserveGramArgs) (sequenceProgram (columnLoop gramColumnBody) gatherGram))

/-- Persistent source addresses remain available for constructing the other Gram factor. -/
theorem gram_cache_source_ports (left:Bool) {t:ℕ} {s f:MachineState}
    (ex:execute (gramCacheProgram left) t s=some f) :
    f.indices 180000=s.indices 180000 ∧ f.indices 178111=s.indices 178111 ∧
    f.indices 178241=s.indices 178241 ∧ f.indices 186202=s.indices 186202 ∧
    f.indices 187300=s.indices 187300 ∧ f.indices 187301=s.indices 187301 ∧
    f.indices 187302=s.indices 187302 ∧ f.indices 187303=s.indices 187303:=by
  cases left <;> repeat' constructor
  all_goals apply execute_keeps_index _ _ _ _ _ ?_ ex;unfold programKeepsIndex;decide +kernel
end NLARootBatch.MomentConstruction
end
