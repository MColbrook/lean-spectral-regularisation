module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFeatureProductsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalPairScheduleWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def atlasSourcePorts:List ℕ:=ticketSourcePorts++[190520,190523,190379,187430,187440]
theorem original_feature_source_ports (side:Bool) {a f:MachineState}{t:ℕ}
    (go:execute (originalFeatureProducts side) t a=some f):∀j∈atlasSourcePorts,f.indices j=a.indices j:=by
  have safe:avoidsIndexSet (originalFeatureProducts side) atlasSourcePorts.contains:=by
    cases side <;> unfold avoidsIndexSet <;> decide +kernel
  intro j hj
  exact index_set_frame _ _ safe go (by simpa using hj)
end NLARootBatch.MomentGeometry
end
