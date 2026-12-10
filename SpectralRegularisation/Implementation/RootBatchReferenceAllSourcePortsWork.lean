module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllGroupSourcesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.TriangularPreparation

theorem all_group_sources_keep_ports {s f : MachineState} {t : ℕ}
    (ex : execute allReferenceGroupSources t s=some f) : ∀ k∈staticSweepPorts,f.indices k=s.indices k := by
  have code : ∀ k∈staticSweepPorts,programKeepsIndex allReferenceGroupSources k:=by
    unfold programKeepsIndex;decide +kernel
  intro k hk;exact execute_keeps_index _ _ _ _ _ (code k hk) ex

/-- The extra final Q slot follows the N occupied slots on each bank. -/
theorem tail_record_outside {N R L : ℕ} (disjoint : R+21*(N+1)≤L) (left other : Bool) (offset : ℕ)
    (within : offset<21) :
    let x:=(if left then L else R)+21*N+offset
    x<(if other then L else R) ∨ (if other then L else R)+21*N≤x := by
  cases left <;> cases other <;> simp <;> omega
end NLARootBatch.ReferenceTransport
end
