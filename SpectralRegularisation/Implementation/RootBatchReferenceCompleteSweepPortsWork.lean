module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver

/-- Immutable registers used to feed the second orientation after the first
group loop. The two loop counters are intentionally absent. -/
def staticSweepPorts : List ℕ := [178100,180012,180013,183040,183041,183049,183030,183031,181210,181211,181212,181213,
  114352,114003,120002,120003,120004,178110,178111,178240,178241]

theorem thin_sweep_preserves_ports (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (countedGroups (constructThinGroup left)) t s=some f) :
    ∀ k∈staticSweepPorts,f.indices k=s.indices k := by
  have safe : ∀ k∈staticSweepPorts,programKeepsIndex (countedGroups (constructThinGroup left)) k:=by
    cases left <;> unfold programKeepsIndex <;> decide +kernel
  intro k h;exact execute_keeps_index _ _ _ _ _ (safe k h) ex
end NLARootBatch.ReferenceTransport
end
