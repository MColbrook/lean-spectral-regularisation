module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedRestoreWork

@[expose] public section

/-! One fixed actual program, chosen before every input, performs the whole
column normalization and inverse-dual update in quadratic charged time.
All vector positivity and guarded divisions are discharged internally. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalization

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with}

theorem columnNormalizationProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0)
    (hX : initial.indices 91084+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91085+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hYX : sourceY initial*sourceX initial=1) (hXY : sourceX initial*sourceY initial=1) :
    ∃ ticks final,execute columnNormalizationProgram ticks initial=some final ∧
      Halted columnNormalizationProgram final ∧ final.pc=size ∧
      ticks ≤ 1000*(initial.indices 0+1)^2 ∧ Result initial final := by
  obtain ⟨tP,sP,hTraceP,hClockP,hP⟩:=NLARootSeedColumnNormalizationAllocatedPrelude.prelude_correct
    (initial.indices 0) (initial.indices 31) initial (by omega) hp rfl rfl hX hY
  obtain ⟨tR,sR,hTraceR,hClockR,hR⟩:=NLARootSeedColumnNormalizationAllocatedRows.rows_correct
    (initial.indices 31) initial sP hP hYX
  obtain ⟨tT,sT,hTraceT,hClockT,hT⟩:=NLARootSeedColumnNormalizationAllocatedPost.post_correct
    (initial.indices 31) initial sR (by omega) hR
  obtain ⟨done,hTraceD,hD⟩:=NLARootSeedColumnNormalizationAllocatedRestore.restore_correct initial sT hT hYX hXY
  have hTracePR:=NLARootSeedTriangularJoin.chain_append hTraceP _ sR _ hTraceR
  have hTracePRT:=NLARootSeedTriangularJoin.chain_append hTracePR _ sT _ hTraceT
  have hTraceAll:=NLARootSeedTriangularJoin.chain_append hTracePRT _ done _ hTraceD
  have hTrace : ChainExecution sources initial (tP+tR+tT+28) done := by
    simpa only [NLARootSeedColumnNormalizationAllocatedPrelude.prefixSources,
      NLARootSeedColumnNormalizationAllocatedRows.rowsSources,
      NLARootSeedColumnNormalizationAllocatedPost.postSources,
      NLARootSeedColumnNormalizationAllocatedRestore.restoreSources,sources,List.append_assoc,
      List.cons_append,List.nil_append] using hTraceAll
  have hClock : tP+tR+tT+28 ≤ 1000*(initial.indices 0+1)^2 := by
    apply NLARootSeedColumnNormalizationAllocatedGeometry.clock_bound
    omega
  exact ⟨tP+tR+tT+28,{done with pc:=size},chain_executes hTrace hp,
    program_halted _ rfl,rfl,hClock,result_pc_transfer hD size⟩

theorem exists_fixed_column_normalization :
    ∃ p : Program,∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
      initial.indices 91084+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91085+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      sourceY initial*sourceX initial=1 → sourceX initial*sourceY initial=1 →
      ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
        ticks ≤ 1000*(initial.indices 0+1)^2 ∧ Result initial final := by
  refine ⟨columnNormalizationProgram,?_⟩
  intro initial hp hn hX hY hYX hXY
  obtain ⟨ticks,final,he,hh,_,ht,h⟩:=columnNormalizationProgram_correct initial hp hn hX hY hYX hXY
  exact ⟨ticks,final,he,hh,ht,h⟩

end NLARootSeedColumnNormalizationAllocatedRoot
end
