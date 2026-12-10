module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalTaylorAndNearAtlasWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 9000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARealRegisterFrames
def frozenMomentHeaders:List ℕ:=[187460,187461,187462,187463,187480,187481,192130,192131,192132,192133,192134,192135]
theorem original_mixed_header_frame {a f:MachineState}{t:ℕ}(side:Bool)(go:execute (originalTaylorAndNearAtlas side) t a=some f):
    (∀i∈frozenMomentHeaders,f.indices i=a.indices i) ∧ f.registers 187464=a.registers 187464:=by
  constructor
  · have kept:avoidsIndexSet (originalTaylorAndNearAtlas side) frozenMomentHeaders.contains:=by
      cases side <;>unfold avoidsIndexSet <;>decide +kernel
    intro i hi;exact index_set_frame _ _ kept go (by simpa using hi)
  · apply execute_keeps_real _ _ _ _ _ _ go
    cases side <;>unfold programKeepsReal <;>decide +kernel
end NLARootBatch.MomentGeometry
end
