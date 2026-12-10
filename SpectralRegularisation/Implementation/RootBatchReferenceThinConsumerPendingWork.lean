module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinConsumerRowsWork
public import SpectralRegularisation.Implementation.RootBatchSceneAfterThinWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors

/-- Connect the actual two-plane factor data to the target consumer's
descriptor view. The eleven complementary fields supply GroupPrecision. -/
theorem FactoredNumerator.pending_thin {n r l start rows matrix poles b q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {source packed view : MachineState}
    (h : FactoredNumerator left D levels start rows matrix poles b q U source packed)
    (config : GroupPrecision view n b rows q)
    (cols : ∀ p,view.indices (columnPort p)=packed.indices (planeColumn p))
    (bias : ∀ p,view.indices (biasPort p)=packed.indices (planeBias p))
    (front : packed.indices 31≤view.indices 31) (mem : ∀ x,x<packed.indices 31 → view.memory x=packed.memory x) :
    PendingThin view n b rows q (fun p i j=>complexPlane p (U i j)) := by
  refine ⟨config,?_,?_,?_,?_⟩
  · intro p i hi j hj;exact bounded_plane p (U i j) (h.basis i hi j hj).2
  · intro p;rw [cols];exact (h.tables_live p).1.trans front
  · intro p;rw [bias];exact (h.tables_live p).2.trans front
  · intro p;rw [cols,bias];exact (h.planes p).transport _ (h.tables_live p).1 (h.tables_live p).2 mem
end NLARootBatch.ReferenceTransport
end
