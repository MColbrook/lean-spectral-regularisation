module

public import SpectralRegularisation.Implementation.RootBatchRDirectoryTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- Adapted from RDirectoryReady.transport. Only the five-word metadata region has to survive an earlier pass in the other descriptor arena. -/
theorem RDirectoryReady.transport_from_metadata {n : ℕ} {levels : Fin n → ℕ} {left : Bool}
    {R : ℕ → ℕ → ℂ} {a f : MachineState} (h : RDirectoryReady levels left R a)
    (dimension : f.indices 133020=a.indices 133020)
    (ports : ∀ k, k∈[180013,183040,183041,183030,183031,183049] → f.indices k=a.indices k)
    (grow : a.indices 31 ≤ f.indices 31)
    (prefixMemory : ∀ x, x<a.indices 180013+5*groupCount levels → f.memory x=a.memory x)
    (arrayMemory : ∀ x, a.indices 183049≤x → x<a.indices 31 → f.memory x=a.memory x) :
    RDirectoryReady levels left R f := by
  have arena : f.indices (descriptorArenaPort left)=a.indices (descriptorArenaPort left) :=
    ports _ (by cases left <;> simp [descriptorArenaPort])
  have source : f.indices (rowMajorRPort left)=a.indices (rowMajorRPort left) :=
    ports _ (by cases left <;> simp [rowMajorRPort])
  have floor : f.indices 183049=a.indices 183049 := ports _ (by simp)
  have metadataPort : f.indices 180013=a.indices 180013 := ports _ (by simp)
  refine ⟨h.positive,dimension.trans h.dimension,?_,h.rows,h.width,?_,h.budget,?_,h.bound,?_,?_,?_,?_⟩
  · intro g
    rw [metadataPort]
    obtain ⟨w0,w1,w2,w3,w4⟩ := h.rowsStored g
    have word (o : ℕ) (small : o<5) :
        f.memory (a.indices 180013+5*g.val+o)=a.memory (a.indices 180013+5*g.val+o) := by
      apply prefixMemory
      have up := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt g.isLt)
      have span := h.metadataLow
      omega
    refine ⟨?_,(word 1 (by decide)).trans w1,(word 2 (by decide)).trans w2,
      (word 3 (by decide)).trans w3,(word 4 (by decide)).trans w4⟩
    have zero : f.memory (a.indices 180013+5*g.val)=a.memory (a.indices 180013+5*g.val) := by
      simpa only [Nat.add_zero] using word 0 (by decide)
    exact zero.trans w0
  · rw [source]; exact h.live.trans grow
  · intro i hi j hj
    rw [source]
    have bound : i*n+j+1 ≤ n*n := by
      have up := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at up
      omega
    have same : NLAPolynomialDegree.readComplex f.memory (a.indices (rowMajorRPort left)) (i*n+j)=
        NLAPolynomialDegree.readComplex a.memory (a.indices (rowMajorRPort left)) (i*n+j) := by
      apply Complex.ext
      · apply arrayMemory <;> have low := h.arrayLow <;> have live := h.live <;> omega
      · apply arrayMemory <;> have low := h.arrayLow <;> have live := h.live <;> omega
    exact same.trans (h.input i hi j hj)
  · rw [floor]; exact h.floorLive.trans grow
  · rw [arena,floor]; exact h.recordLow
  · rw [metadataPort,arena]; exact h.metadataLow
  · rw [floor,source]; exact h.arrayLow

end NLARootBatch.TriangularPreparation
end
