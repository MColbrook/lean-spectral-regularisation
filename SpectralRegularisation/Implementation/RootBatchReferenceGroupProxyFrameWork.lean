module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllSourcePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

theorem all_group_sources_keep_proxy {s f : MachineState} {t : ℕ}
    (ex : execute allReferenceGroupSources t s=some f) : f.indices 118000=s.indices 118000 ∧ f.indices 120001=s.indices 120001 := by
  constructor <;> apply execute_keeps_index _ _ _ _ _ _ ex <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.ReferenceTransport
end
