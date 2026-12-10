module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothOccupiedRWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteSweepPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport

/-- The original-sort and numerator coordinates are needed after copying both
triangular banks and before scanning either original numerator. -/
theorem both_r_preserves_source_ports {s f : MachineState} {t : ℕ} (ex : execute bothOccupiedR t s=some f) :
    ∀ k∈staticSweepPorts,f.indices k=s.indices k := by
  have code : ∀ k∈staticSweepPorts,programKeepsIndex bothOccupiedR k:=by
    unfold programKeepsIndex;decide +kernel
  intro k hk;exact execute_keeps_index _ _ _ _ _ (code k hk) ex
end NLARootBatch.TriangularPreparation
end
