module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationStagesWork

@[expose] public section

/-! One fixed executed transpose/normalization/transpose prefix for arbitrary
nonzero candidate columns. Input arrays need not be inverse matrices.
The output is an actual normalized row-major matrix and physical factor
table, with the existing honest quadratic clock and complete frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationPrefix
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedPhysicalGramVector

def sources : List Program :=
  NLARootSeedColumnNormalizationAllocatedPrelude.prefixSources++
    NLARootSeedColumnNormalizationAllocatedRows.rowsSources++
    NLARootSeedColumnNormalizationAllocatedPost.postSources

def size : ℕ := (sources.map List.length).sum

def program : Program := chainCode sources 0 size++[.halt]

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem result_pc_transfer {front : ℕ} {initial final : MachineState}
    (h : NLARootSeedColumnNormalizationAllocatedPost.Result front initial final) (pc : ℕ) :
    NLARootSeedColumnNormalizationAllocatedPost.Result front initial {final with pc:=pc} :=
  {h with cache:={h.cache with},storage:={h.storage with},frame:={h.frame with}}

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0)
    (hX : initial.indices 91084+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91085+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hNonzero : ∀ j : Fin (initial.indices 0),
      matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j≠0) :
    ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
      final.pc=size ∧ ticks ≤ 1000*(initial.indices 0+1)^2 ∧
      NLARootSeedColumnNormalizationAllocatedPost.Result (initial.indices 31) initial final := by
  obtain ⟨tP,sP,hTraceP,hClockP,hP⟩:=NLARootSeedColumnNormalizationAllocatedPrelude.prelude_correct
    (initial.indices 0) (initial.indices 31) initial (by omega) hp rfl rfl hX hY
  obtain ⟨tR,sR,hTraceR,hClockR,hR⟩:=NLARootCandidateNormalizationStages.rows_correct_nonzero
    (initial.indices 31) initial sP hP hNonzero
  obtain ⟨tT,sT,hTraceT,hClockT,hT⟩:=NLARootSeedColumnNormalizationAllocatedPost.post_correct
    (initial.indices 31) initial sR (by omega) hR
  have hTracePR:=NLARootSeedTriangularJoin.chain_append hTraceP _ sR _ hTraceR
  have hTraceAll:=NLARootSeedTriangularJoin.chain_append hTracePR _ sT _ hTraceT
  have hTrace : ChainExecution sources initial (tP+tR+tT) sT := by
    simpa only [sources,List.append_assoc] using hTraceAll
  have he:=NLARootChargedChainEndpoint.chain_executes sources size
    (by simp [sources,NLARootSeedColumnNormalizationAllocatedPrelude.prefixSources])
      initial sT (tP+tR+tT) hp hTrace
  have hClock : tP+tR+tT ≤ 1000*(initial.indices 0+1)^2 := by
    apply NLARootSeedColumnNormalizationAllocatedGeometry.clock_bound
    omega
  exact ⟨tP+tR+tT,{sT with pc:=size},he,program_halted _ rfl,rfl,hClock,result_pc_transfer hT size⟩

end NLARootCandidateNormalizationPrefix
end
