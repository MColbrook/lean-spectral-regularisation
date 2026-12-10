module

public import SpectralRegularisation.Implementation.RootBatchOriginalLoggedRescanWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithHeadReadoutWork
public import SpectralRegularisation.Implementation.RootBatchMomentLogOriginalFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.FinalQ NLARootBatch.MomentConstruction NLARootRecurrentSelector
def oldLogPorts : List ℕ := [91010,130800,130802,130803,130804,131141,131202]
theorem indexed_stage_frame {op:Program}{a f:MachineState}{t:ℕ}(ok:avoidsIndexSet op oldLogPorts.contains)
    (go:execute op t a=some f):∀ i∈oldLogPorts,f.indices i=a.indices i:=by
  intro i hi;exact index_set_frame _ _ ok go (by simpa using hi)
theorem setup_sweep_log_ports {a f:MachineState}{t:ℕ}(go:execute actualBatchGroupSources t a=some f):
    ∀ i∈oldLogPorts,f.indices i=a.indices i:=by
  apply indexed_stage_frame _ go
  unfold avoidsIndexSet oldLogPorts;decide +kernel
theorem second_scan_log_ports {a f:MachineState}{t:ℕ}(go:execute secondSelector t a=some f):
    ∀ i∈oldLogPorts,f.indices i=a.indices i:=by
  apply indexed_stage_frame _ go
  unfold avoidsIndexSet oldLogPorts;decide +kernel
end NLARootBatch.Log.Pack
end
