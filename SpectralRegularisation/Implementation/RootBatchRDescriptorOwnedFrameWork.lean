module

public import SpectralRegularisation.Implementation.RootBatchStoredRDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- Reuse the StoredRDescriptor.transport proof with only the eleven R-owned words fixed; the thin writer may fill its disjoint fields. -/
theorem StoredRDescriptor.transport_owned {floor top top' base n b d m : ℕ} {cols bias : Bool → ℕ}
    {mat : Bool → ℕ → ℕ → ℝ} {memory memory' : ℕ → ℝ}
    (h : StoredRDescriptor floor top base n b d m cols bias mat memory) (grow : top ≤ top')
    (record : ∀ o, o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst → memory' (base+o) = memory (base+o))
    (arrays : ∀ x, floor ≤ x → x<top → memory' x = memory x) :
    StoredRDescriptor floor top' base n b d m cols bias mat memory' := by
  refine ⟨h.recordLow,h.columnLow,h.biasLow,fun p => (h.columnLive p).trans grow,
    fun p => (h.biasLive p).trans grow,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.positive,h.small,h.budget,h.bounds,?_⟩
  · exact (record 1 (by decide)).trans h.sizeWord
  · exact (record 2 (by decide)).trans h.bitsWord
  · exact (record 10 (by decide)).trans h.heightWord
  · exact (record 11 (by decide)).trans h.realColumnWord
  · exact (record 12 (by decide)).trans h.imagColumnWord
  · exact (record 13 (by decide)).trans h.realBiasWord
  · exact (record 14 (by decide)).trans h.imagBiasWord
  · exact (record 15 (by decide)).trans h.meshWord
  · exact (record 16 (by decide)).trans h.shiftWord
  · exact (record 17 (by decide)).trans h.radixWord
  · exact (record 20 (by decide)).trans h.placeWord
  · intro p
    refine ⟨?_,?_⟩
    · intro j hj
      exact (arrays _ (by have lo := h.columnLow p; omega)
        (by have live := h.columnLive p; omega)).trans ((h.data p).columns j hj)
    · intro i hi
      exact (arrays _ (by have lo := h.biasLow p; omega)
        (by have live := h.biasLive p; omega)).trans ((h.data p).biases i hi)

end NLARootBatch.TriangularPreparation
end
