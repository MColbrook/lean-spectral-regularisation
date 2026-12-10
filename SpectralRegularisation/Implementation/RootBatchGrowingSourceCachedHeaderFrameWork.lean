module

public import SpectralRegularisation.Implementation.RootBatchGenuineGrowingNumeratorFloorsWork
public import SpectralRegularisation.Implementation.RootBatchImmutableFactorCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 19000000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
def growingCachePorts:List ℕ:=[107710,114003,114352,120002,120003,120004,130800,131202,180012,180013,183040,183041,183049]
theorem growing_retains_cache_and_log_headers {a f:MachineState}{t:ℕ}(go:execute growingSourceProgram t a=some f):
    ∀i∈growingCachePorts,f.indices i=a.indices i:=by
  have valid:avoidsIndexSet growingSourceProgram growingCachePorts.contains:=by unfold avoidsIndexSet growingCachePorts;decide +kernel
  intro i h;exact index_set_frame _ _ valid go (by simpa using h)
end NLARootBatch.FactoredPerturbation
end
