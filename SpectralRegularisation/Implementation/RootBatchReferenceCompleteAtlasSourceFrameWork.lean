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
def activeSourcePorts:List ℕ:=[113707,140017,180000,185150,185151,186203,187430,187431,187432,187433,187434,
  187440,187441,187442,187443,187444,187460,187461,187462,187463,187480,187481,187500,187530,187531,187532,187533,
  193270,193271,193272,193273,193274,193275,193276,193277]
theorem complete_atlas_keeps_sources {a f:MachineState}{t:ℕ}(side:Bool)(ex:execute (originalCompleteMomentAtlas side) t a=some f):
    (∀i∈activeSourcePorts,f.indices i=a.indices i) ∧ f.registers 106180=a.registers 106180:=by
  constructor
  · have keep:avoidsIndexSet (originalCompleteMomentAtlas side) activeSourcePorts.contains:=by
      cases side <;>unfold avoidsIndexSet <;>decide +kernel
    intro i hi;exact index_set_frame _ _ keep ex (by simpa using hi)
  · apply execute_keeps_real _ _ _ _ _ _ ex
    cases side <;>unfold programKeepsReal <;>decide +kernel
end NLARootBatch.MomentGeometry
end
