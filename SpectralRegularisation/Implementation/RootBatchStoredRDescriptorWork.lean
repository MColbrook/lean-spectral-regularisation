module

public import SpectralRegularisation.Implementation.RootBatchStoreResidentRFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- Persistent R arrays and words, independent of later scratch registers. -/
structure StoredRDescriptor (floor top base n b d m : ℕ) (cols bias : Bool → ℕ)
    (mat : Bool → ℕ → ℕ → ℝ) (memory : ℕ → ℝ) : Prop where
  recordLow : base+21 ≤ floor
  columnLow : ∀ p, floor ≤ cols p
  biasLow : ∀ p, floor ≤ bias p
  columnLive : ∀ p, cols p+m ≤ top
  biasLive : ∀ p, bias p+d ≤ top
  sizeWord : memory (base+1) = (m:ℝ)
  bitsWord : memory (base+2) = ((26*b:ℕ):ℝ)
  heightWord : memory (base+10) = (d:ℝ)
  realColumnWord : memory (base+11) = (cols false:ℝ)
  imagColumnWord : memory (base+12) = (cols true:ℝ)
  realBiasWord : memory (base+13) = (bias false:ℝ)
  imagBiasWord : memory (base+14) = (bias true:ℝ)
  meshWord : memory (base+15) = groupMesh b
  shiftWord : memory (base+16) = (groupMantissa b:ℝ)
  radixWord : memory (base+17) = ((2^(26*b):ℕ):ℝ)
  placeWord : memory (base+20) = ((2^(26*b):ℕ):ℝ)^d
  positive : 2 ≤ n
  small : m ≤ n
  budget : (2*n)^4 ≤ 2^b
  bounds : ∀ p i, i<d → ∀ j, j<m → |mat p i j| ≤ 1
  data : ∀ p, Resident (26*b) d m (groupMantissa b:ℤ)
    (fun i j => meshInt (mat p i j) (groupMesh b)) (cols p) (bias p) memory

theorem StoredRDescriptor.transport {floor top top' base n b d m : ℕ} {cols bias : Bool → ℕ}
    {mat : Bool → ℕ → ℕ → ℝ} {memory memory' : ℕ → ℝ}
    (h : StoredRDescriptor floor top base n b d m cols bias mat memory) (grow : top ≤ top')
    (record : ∀ o, o<21 → memory' (base+o) = memory (base+o))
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
