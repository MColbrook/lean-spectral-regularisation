module

public import SpectralRegularisation.Implementation.RootBatchSourceViewAcrossNumeratorStagingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecisionMachine NLARootBatch.PrecisionGroups NLAFastL1RecordMemory

theorem SourceView.across_rank_history {n F lo hi : ℕ} {levels : Fin n → ℕ} {X W : CMatrix n}
    {poles : Fin n → ℂ} {s g : MachineState} (src : SourceView n levels X W poles F s)
    (live : F ≤ g.indices 31) (lower : ∀ a, a<lo → g.memory a=s.memory a)
    (upper : ∀ a, hi≤a → a<F → g.memory a=s.memory a)
    (oldX:s.indices 120002+2*n*n≤lo)(oldW:s.indices 120003+2*n*n≤lo)(oldNodes:s.indices 120004+2*n≤lo)
    (newNorm:hi≤s.indices 114003)(newTable:hi≤s.indices 114352)
    (ports : ∀ k, k ∈ [114003,114352,120002,120003,120004] → g.indices k=s.indices k) :
    SourceView n levels X W poles F g := by
  have tbl := ports 114352 (by decide)
  have normp := ports 114003 (by decide)
  have xp := ports 120002 (by decide)
  have wp := ports 120003 (by decide)
  have vp := ports 120004 (by decide)
  have earlierWords : ∀a,a<lo → g.memory a=s.memory a:=lower
  refine ⟨live,by rw [tbl];exact src.table,by rw [normp];exact src.norms,by rw [xp];exact src.right,by rw [wp];exact src.left,by rw [vp];exact src.nodes,?_,?_,?_,?_,?_⟩
  · rw [tbl]
    apply pointwise_records
    intro i hi
    have bound : i<n := by simpa only [sorted_length] using hi
    have old := read_stored_row s.memory (s.indices 114352) _ i hi src.rows
    rw [← old]
    unfold NLAFastL1Record.readRecord
    have cap := src.table
    rw [upper (s.indices 114352+3*i) (by omega) (by omega),upper (s.indices 114352+3*i+1) (by omega) (by omega),upper (s.indices 114352+3*i+2) (by omega) (by omega)]
  · rw [←src.physical_right]
    unfold physicalX
    rw [xp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ earlierWords oldX
  · rw [←src.physical_left]
    unfold physicalW
    rw [wp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ earlierWords oldW
  · rw [←src.physical_poles]
    unfold physicalValues
    rw [vp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix _ _ _ _ _ earlierWords oldNodes
  · intro i
    have cap:=src.norms;have lt:=i.isLt
    rw [normp,upper _ (by omega) (by omega)]
    exact src.squares i
end NLARootBatch.ReferenceTransport
end
