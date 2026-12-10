module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCacheSpatialGramCellWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 45000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
def spatialCellSourcePorts:List ℕ:=[113707,113711,113712,114003,114352,118000,120001,120002,120003,120004,
  178100,179060,179061,180000,180012,180013,181210,181211,181212,181213,183040,183041,183049,185150,185151,186203,
  186215,186230,186231,187430,187431,187432,187433,187434,187440,187441,187442,187443,187444,
  187460,187461,187462,187463,187480,187481,190302,190345,190378,190379,190480,190481,190482,190483,190490,190491,190492,190520,190521,190522,190523,190524,191000]
theorem cached_cell_source_controls (side:Bool){a f:MachineState}{t:ℕ}(ex:execute (cacheSpatialCell side) t a=some f):
    ∀i∈spatialCellSourcePorts,f.indices i=a.indices i:=by
  have ok:avoidsIndexSet (cacheSpatialCell side) spatialCellSourcePorts.contains:=by cases side <;>unfold avoidsIndexSet <;>decide +kernel
  intro i hi;exact index_set_frame _ _ ok ex (by simpa using hi)
end NLARootBatch.MomentConstruction
end
