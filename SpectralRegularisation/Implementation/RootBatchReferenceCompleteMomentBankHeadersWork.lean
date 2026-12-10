module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalCompleteMomentAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalMixedHeaderFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 13000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARealRegisterFrames NLARootBatch.MomentConstruction
def targetBankHeaders:List ℕ:=[187460,187461,187462,187463,187480,187481,187500,187530,187531,187532,187533,192130,192131,192132,192133,192134,192135]
theorem complete_moment_bank_headers {a f:MachineState}{t:ℕ}(side:Bool)(go:execute (originalCompleteMomentAtlas side) t a=some f):
    (∀i∈targetBankHeaders,f.indices i=a.indices i) ∧ f.registers 187464=a.registers 187464:=by
  constructor
  · have kept:avoidsIndexSet (originalCompleteMomentAtlas side) targetBankHeaders.contains:=by
      cases side <;>unfold avoidsIndexSet <;>decide +kernel
    intro i hi;exact index_set_frame _ _ kept go (by simpa using hi)
  · apply execute_keeps_real _ _ _ _ _ _ go
    cases side <;>unfold programKeepsReal <;>decide +kernel
end NLARootBatch.MomentGeometry
end
