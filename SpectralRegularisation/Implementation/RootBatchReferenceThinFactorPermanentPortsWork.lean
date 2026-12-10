module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceFactorEndWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

def permanentSourcePorts : List ℕ :=
  [114003,114352,120002,120003,120004,178100,180012,180013,181210,181211,181212,181213,181220,183030,183031,183040,183041]

theorem occupied_factor_source_ports (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (occupiedFactorProgram left) t s=some f) :
    ∀ k∈permanentSourcePorts,f.indices k=s.indices k := by
  have code : ∀ k∈permanentSourcePorts,programKeepsIndex (occupiedFactorProgram left) k:=by
    cases left <;> unfold programKeepsIndex <;> decide +kernel
  intro k hk;exact execute_keeps_index _ _ _ _ _ (code k hk) ex
end NLARootBatch.ReferenceTransport
end
