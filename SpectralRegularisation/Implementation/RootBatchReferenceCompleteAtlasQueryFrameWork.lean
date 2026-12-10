module

public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteMomentBankHeadersWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceControlsWork
public import SpectralRegularisation.Implementation.RootBatchMomentAtlasHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 160000
set_option maxHeartbeats 18000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARootBatch.MomentConstruction
def activeQueryPorts:List ℕ:=[190490,190492,190491,190425,190365,190302,190340,190544]
theorem complete_atlas_keeps_query {a f:MachineState}{t:ℕ}(side:Bool)(ex:execute (originalCompleteMomentAtlas side) t a=some f):
    (∀i∈activeQueryPorts,f.indices i=a.indices i) ∧ f.registers 106180=a.registers 106180:=by
  constructor
  · have keep:avoidsIndexSet (originalCompleteMomentAtlas side) activeQueryPorts.contains:=by
      cases side <;>unfold avoidsIndexSet <;>decide +kernel
    intro i hi;exact index_set_frame _ _ keep ex (by simpa using hi)
  · apply execute_keeps_real _ _ _ _ _ _ ex
    cases side <;>unfold programKeepsReal <;>decide +kernel
end NLARootBatch.MomentGeometry
end
