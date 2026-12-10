module

public import SpectralRegularisation.Implementation.RootBatchOccupiedRBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- Persistent genuine inputs shared by all occupied R groups. -/
structure RDirectoryReady {n : ℕ} (levels : Fin n → ℕ) (left : Bool)
    (R : ℕ → ℕ → ℂ) (a : MachineState) : Prop where
  positive : 2 ≤ n
  dimension : a.indices 133020 = n
  rowsStored : ∀ g, StoredRun levels (a.indices 180013) g a.memory
  rows : ∀ g, height levels g ≤ n
  width : ∀ g, runStart levels g+groupSize levels g ≤ n
  live : a.indices (rowMajorRPort left)+2*(n*n) ≤ a.indices 31
  budget : ∀ g, (2*n)^4 ≤ 2^(2^groupLevel levels g)
  input : ∀ i<n, ∀ j<n, NLAPolynomialDegree.readComplex a.memory
    (a.indices (rowMajorRPort left)) (i*n+j) = R i j
  bound : ∀ i<n, ∀ j<n, ‖R i j‖ ≤ 4
  floorLive : a.indices 183049 ≤ a.indices 31
  recordLow : a.indices (descriptorArenaPort left)+21*(groupCount levels+1) ≤ a.indices 183049
  metadataLow : a.indices 180013+5*groupCount levels ≤ a.indices (descriptorArenaPort left)
  arrayLow : a.indices 183049 ≤ a.indices (rowMajorRPort left)

theorem RDirectoryReady.at_group {n : ℕ} {levels : Fin n → ℕ} {left : Bool}
    {R : ℕ → ℕ → ℂ} {a : MachineState} (h : RDirectoryReady levels left R a)
    (g : Fin (groupCount levels)) (current : a.indices 181220 = g.val) :
    OccupiedRInputs levels g left R a := by
  refine ⟨h.positive,current,h.dimension,h.rowsStored g,h.rows g,h.width g,h.live,h.budget g,?_,?_,h.floorLive,?_⟩
  · intro i hi j hj
    simpa only [Nat.add_assoc] using h.input i (hi.trans_le (h.rows g)) (runStart levels g+j) (by have width := h.width g; omega)
  · intro i hi j hj
    exact h.bound i (hi.trans_le (h.rows g)) (runStart levels g+j) (by have width := h.width g; omega)
  · have order : 21*(g.val+1) ≤ 21*(groupCount levels+1) := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.add_le_add_left order _).trans h.recordLow

theorem occupied_r_body_keeps_dimension (left : Bool) {a f : MachineState} {t : ℕ}
    (run : execute (constructOccupiedR left) t a = some f) : f.indices 133020=a.indices 133020 := by
  apply execute_keeps_index _ _ _ _ _ _ run
  cases left <;> unfold programKeepsIndex <;> decide +kernel

end NLARootBatch.TriangularPreparation
end

