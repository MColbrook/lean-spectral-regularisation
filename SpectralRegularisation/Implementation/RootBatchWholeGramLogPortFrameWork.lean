module

public import SpectralRegularisation.Implementation.RootBatchComputedSweepOriginalLogPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 65536
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.MomentConstruction
theorem integer_stage_log_ports {a f:MachineState}{t:ℕ}(go:execute referenceIntegerGrams t a=some f):
    ∀ i∈oldLogPorts,f.indices i=a.indices i:=by
  apply indexed_stage_frame _ go
  unfold avoidsIndexSet oldLogPorts;decide +kernel
end NLARootBatch.Log.Pack
end
