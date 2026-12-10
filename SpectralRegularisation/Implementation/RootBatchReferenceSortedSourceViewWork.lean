module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.PrecisionGroups NLAFastL1RecordMemory NLAFastL1Record

/-- The sorted list, norm cache, source matrices and poles reside strictly below
a fixed frontier. Later QR allocations may grow beyond this frontier. -/
structure SourceView (n : ℕ) (levels : Fin n → ℕ) (X W : CMatrix n)
    (poles : Fin n → ℂ) (frozen : ℕ) (s : MachineState) : Prop where
  live : frozen ≤ s.indices 31
  table : s.indices 114352 + 3*n ≤ frozen
  norms : s.indices 114003 + 2*n ≤ frozen
  right : s.indices 120002 + 2*n*n + 2*n ≤ frozen
  left : s.indices 120003 + 2*n*n ≤ frozen
  nodes : s.indices 120004 + 2*n ≤ frozen
  rows : ReadsRows s.memory (s.indices 114352) (sortedPrecisionRecords levels)
  physical_right : physicalX n s = X
  physical_left : physicalW n s = W
  physical_poles : physicalValues n s = poles
  squares : ∀ i : Fin n, s.memory (s.indices 114003 + 2*i.val) = (rowLength W i)^2

theorem SourceView.transport {n F : ℕ} {levels : Fin n → ℕ} {X W : CMatrix n}
    {poles : Fin n → ℂ} {s g : MachineState} (src : SourceView n levels X W poles F s)
    (live : F ≤ g.indices 31) (mem : ∀ a, a < F → g.memory a = s.memory a)
    (ports : ∀ k, k ∈ [114003,114352,120002,120003,120004] → g.indices k=s.indices k) :
    SourceView n levels X W poles F g := by
  have tbl := ports 114352 (by decide)
  have normp := ports 114003 (by decide)
  have xp := ports 120002 (by decide)
  have wp := ports 120003 (by decide)
  have vp := ports 120004 (by decide)
  refine ⟨live,by rw [tbl];exact src.table,by rw [normp];exact src.norms,by rw [xp];exact src.right,by rw [wp];exact src.left,by rw [vp];exact src.nodes,?_,?_,?_,?_,?_⟩
  · rw [tbl]
    apply pointwise_records
    intro i hi
    have bound : i<n := by simpa only [sorted_length] using hi
    have old := read_stored_row s.memory (s.indices 114352) _ i hi src.rows
    rw [← old]
    unfold readRecord
    have cap := src.table
    rw [mem (s.indices 114352+3*i) (by omega),mem (s.indices 114352+3*i+1) (by omega),mem (s.indices 114352+3*i+2) (by omega)]
  · rw [←src.physical_right]
    unfold physicalX
    rw [xp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem
      (by have cap := src.right; omega)
  · rw [←src.physical_left]
    unfold physicalW
    rw [wp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem src.left
  · rw [←src.physical_poles]
    unfold physicalValues
    rw [vp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix _ _ _ _ _ mem src.nodes
  · intro i
    rw [normp,mem _ (by have cap := src.norms; have := i.isLt; omega)]
    exact src.squares i
end NLARootBatch.ReferenceTransport
end
