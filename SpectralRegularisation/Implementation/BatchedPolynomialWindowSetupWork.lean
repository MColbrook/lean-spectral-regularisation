module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (L : Layout) (s : MachineState) (h : Inputs L s) :
    Cached L 0 0 0 (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  change ∀ a∈setupAssignments, t.indices (destination a)=value a t.indices at eqn
  have writes : ∀ a∈setupAssignments, 12700 ≤ destination a := by simp [setupAssignments,destination]
  have keep (i : ℕ) (hi : i<12700) : t.indices i=s.indices i := by
    apply run_index_outside
    intro a ha
    have hw := writes a ha
    omega
  have h0 : t.indices 12719=0 := eqn (.literal 12719 0) (by simp [setupAssignments])
  have h1 : t.indices 12720=1 := eqn (.literal 12720 1) (by simp [setupAssignments])
  have h2 : t.indices 12721=2 := eqn (.literal 12721 2) (by simp [setupAssignments])
  have h_outRows : t.indices 12700=L.outRows := by
    simpa only [destination,value,keep 0 (by omega),h.outRows,h0,Nat.add_zero] using
      eqn (.add 12700 0 12719) (by simp [setupAssignments])
  have h_sourceRows : t.indices 12701=L.sourceRows := by
    simpa only [destination,value,keep 1 (by omega),h.sourceRows,h0,Nat.add_zero] using
      eqn (.add 12701 1 12719) (by simp [setupAssignments])
  have h_sourceCols : t.indices 12702=L.sourceCols := by
    simpa only [destination,value,keep 2 (by omega),h.sourceCols,h0,Nat.add_zero] using
      eqn (.add 12702 2 12719) (by simp [setupAssignments])
  have h_sourceCount : t.indices 12703=L.sourceCount := by
    simpa only [destination,value,keep 3 (by omega),h.sourceCount,h0,Nat.add_zero] using
      eqn (.add 12703 3 12719) (by simp [setupAssignments])
  have h_outCount : t.indices 12704=L.outCount := by
    simpa only [destination,value,keep 4 (by omega),h.outCount,h0,Nat.add_zero] using
      eqn (.add 12704 4 12719) (by simp [setupAssignments])
  have h_rowStart : t.indices 12705=L.rowStart := by
    simpa only [destination,value,keep 5 (by omega),h.rowStart,h0,Nat.add_zero] using
      eqn (.add 12705 5 12719) (by simp [setupAssignments])
  have h_colStart : t.indices 12706=L.colStart := by
    simpa only [destination,value,keep 6 (by omega),h.colStart,h0,Nat.add_zero] using
      eqn (.add 12706 6 12719) (by simp [setupAssignments])
  have h_rowStride : t.indices 12709=L.rowStride := by
    simpa only [destination,value,keep 7 (by omega),h.rowStride,h0,Nat.add_zero] using
      eqn (.add 12709 7 12719) (by simp [setupAssignments])
  have h_colStride : t.indices 12710=L.colStride := by
    simpa only [destination,value,keep 8 (by omega),h.colStride,h0,Nat.add_zero] using
      eqn (.add 12710 8 12719) (by simp [setupAssignments])
  have h_rowCap : t.indices 12731=L.rowCap := by
    simpa only [destination,value,keep 9 (by omega),h.rowCap,h0,Nat.add_zero] using
      eqn (.add 12731 9 12719) (by simp [setupAssignments])
  have h_outCols : t.indices 12735=L.outCols := by
    simpa only [destination,value,keep 10 (by omega),h.outCols,h0,Nat.add_zero] using
      eqn (.add 12735 10 12719) (by simp [setupAssignments])
  have h_shift : t.indices 12736=L.shift := by
    simpa only [destination,value,keep 11 (by omega),h.shift,h0,Nat.add_zero] using
      eqn (.add 12736 11 12719) (by simp [setupAssignments])
  have h_source : t.indices 12707=L.source := by
    simpa only [destination,value,keep 15 (by omega),h.source,h0,Nat.add_zero] using
      eqn (.add 12707 15 12719) (by simp [setupAssignments])
  have h_output : t.indices 12708=L.output := by
    simpa only [destination,value,keep 16 (by omega),h.output,h0,Nat.add_zero] using
      eqn (.add 12708 16 12719) (by simp [setupAssignments])
  have h_sourceWords : t.indices 12722=2*L.sourceCount := by
    simpa only [destination,value,h2,h_sourceCount] using eqn (.mul 12722 12721 12703) (by simp [setupAssignments])
  have h_outputWords : t.indices 12723=2*L.outCount := by
    simpa only [destination,value,h2,h_outCount] using eqn (.mul 12723 12721 12704) (by simp [setupAssignments])
  have h_rowStep : t.indices 12724=2*L.rowStride := by
    simpa only [destination,value,h2,h_rowStride] using eqn (.mul 12724 12721 12709) (by simp [setupAssignments])
  have h_colStep : t.indices 12725=2*L.colStride := by
    simpa only [destination,value,h2,h_colStride] using eqn (.mul 12725 12721 12710) (by simp [setupAssignments])
  have h_entries : t.indices 12726=L.outRows*L.outCols := by
    simpa only [destination,value,h_outRows,h_outCols] using eqn (.mul 12726 12700 12735) (by simp [setupAssignments])
  have h_shiftWords : t.indices 12737=2*L.shift := by
    simpa only [destination,value,h2,h_shift] using eqn (.mul 12737 12721 12736) (by simp [setupAssignments])
  have hp : Params L t := ⟨h_outRows,h_sourceRows,h_sourceCols,h_sourceCount,h_outCount,h_rowStart,h_colStart,h_rowStride,h_colStride,h_rowCap,h_outCols,h_shift,h_source,h_output,h0,h1,h2,h_sourceWords,h_outputWords,h_rowStep,h_colStep,h_entries,h_shiftWords⟩
  have hRowOff : t.indices 12727=L.rowStart*(2*L.rowStride) := by
    simpa only [destination,value,h_rowStart,h_rowStep] using eqn (.mul 12727 12705 12724) (by simp [setupAssignments])
  have hColOff : t.indices 12728=L.colStart*(2*L.colStride) := by
    simpa only [destination,value,h_colStart,h_colStep] using eqn (.mul 12728 12706 12725) (by simp [setupAssignments])
  have hBase : t.indices 12730=L.source+L.rowStart*(2*L.rowStride) := by
    simpa only [destination,value,h_source,hRowOff] using eqn (.add 12730 12707 12727) (by simp [setupAssignments])
  have hRowBase : t.indices 12716=rowBase L 0 := by
    simpa only [destination,value,hBase,hColOff,rowBase,Nat.add_zero] using eqn (.add 12716 12730 12728) (by simp [setupAssignments])
  refine ⟨hp,?_⟩
  constructor
  · exact eqn (.literal 12711 0) (by simp [setupAssignments])
  · exact eqn (.literal 12712 0) (by simp [setupAssignments])
  · exact eqn (.literal 12713 0) (by simp [setupAssignments])
  · simpa only [destination,value,h_rowStart,h0] using eqn (.add 12714 12705 12719) (by simp [setupAssignments])
  · simpa only [destination,value,h_colStart,h0] using eqn (.add 12715 12706 12719) (by simp [setupAssignments])
  · exact hRowBase
  · simpa only [destination,value,hRowBase,h0,sourceCursor,Nat.zero_mul] using eqn (.add 12717 12716 12719) (by simp [setupAssignments])
  · simpa only [destination,value,h_output,h0,outputCursor,Nat.zero_mul] using eqn (.add 12718 12708 12719) (by simp [setupAssignments])

end NLABatchedPolynomialWindowSetup
