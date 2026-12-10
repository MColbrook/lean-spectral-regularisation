module

public import SpectralRegularisation.Implementation.RootBatchComputedSweepOriginalLogPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 65536
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.MomentConstruction NLARootRecurrentSelector
theorem integer_stage_nodes_pointer {a f:MachineState}{t:ℕ}(go:execute referenceIntegerGrams t a=some f):
    f.indices 120004=a.indices 120004:=by
  have ok:avoidsIndexSet referenceIntegerGrams ([120004]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  exact index_set_frame _ _ ok go (by decide)
theorem scan_nodes_pointer {a f:MachineState}{t:ℕ}(go:execute secondSelector t a=some f):
    f.indices 120004=a.indices 120004:=by
  have ok:avoidsIndexSet secondSelector ([120004]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  exact index_set_frame _ _ ok go (by decide)
end NLARootBatch.Log.Pack
end
