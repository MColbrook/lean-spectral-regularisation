module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinDirectoryPublicationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors

def thinDataPorts : List ℕ := [31,132852,132853,143000,132754,132751,132854,132780,132870,132871,132872,132873]

theorem FactoredNumerator.with_preserved_ports {n r l start count mat poles b q : ℕ}
    {left : Bool} {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {source a f : MachineState}
    (h : FactoredNumerator left D levels start count mat poles b q U source a)
    (mem : f.memory=a.memory) (ports : ∀ k∈thinDataPorts,f.indices k=a.indices k) :
    FactoredNumerator left D levels start count mat poles b q U source f := by
  have t:=ports 31 (by decide);have s:=ports 132852 (by decide);have w:=ports 143000 (by decide)
  have u:=ports 132854 (by decide);have z:=ports 132780 (by decide)
  have pc (p : Bool) : f.indices (planeColumn p)=a.indices (planeColumn p):=ports _ (by cases p <;> decide)
  have pb (p : Bool) : f.indices (planeBias p)=a.indices (planeBias p):=ports _ (by cases p <;> decide)
  refine ⟨mem ▸ h.raw,s.trans h.size,(ports _ (by decide)).trans h.rank,w.trans h.width,
    (ports _ (by decide)).trans h.source_ptr,(ports _ (by decide)).trans h.pole_ptr,h.small,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [u,t] using h.left_span
  · simpa only [z,t] using h.thin_span
  · simpa only [t] using h.exceptional_span
  · simpa only [t] using h.pole_span
  · simpa only [mem,u] using h.basis
  · simpa only [mem,z] using h.factors
  · intro p;simpa only [mem,pc p,pb p] using h.planes p
  · intro p;simpa only [t,pc p,pb p] using h.tables_live p
  · simpa only [storedCoefficientBound,mem,z] using h.conditioned

theorem written_factor_ports (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (writeGroupThinRecord left) t s=some f) : ∀ k∈thinDataPorts,f.indices k=s.indices k := by
  have code : ∀ k∈thinDataPorts,programKeepsIndex (writeGroupThinRecord left) k:=by cases left <;> unfold programKeepsIndex <;> decide +kernel
  intro k hk;exact execute_keeps_index _ _ _ _ _ (code k hk) ex
end NLARootBatch.ReferenceTransport
end
