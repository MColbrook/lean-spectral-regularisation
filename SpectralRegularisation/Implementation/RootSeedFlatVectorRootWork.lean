module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorExecutionWork
public import SpectralRegularisation.Implementation.RootSeedFlatVectorMeaningWork

@[expose] public section

/-! Actual raw-input endpoint: one fixed all-ones fill/normalization program
chosen before every n>=1 and every initial memory state. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedFlatVectorProgram NLARootSeedFlatVector

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with}

theorem clock_bound (n ticks : ℕ) (ht : ticks ≤ 79*n+135) :
    6*n+47+ticks ≤ 100*n+300 := by omega

theorem flatVectorProgram_correct (initial : MachineState) (hp : initial.pc=0) (hn : 1 ≤ initial.indices 0) :
    ∃ ticks final,execute flatVectorProgram ticks initial=some final ∧ Halted flatVectorProgram final ∧
      final.pc=size ∧ ticks ≤ 100*initial.indices 0+300 ∧ Result initial final := by
  obtain ⟨ready,hTraceP,hP⟩:=NLARootSeedFlatVectorPreparation.preparation_correct initial hp hn
  obtain ⟨ticks,done,hTraceN,hClock,hN⟩:=NLARootSeedFlatVectorExecution.normalization_correct initial ready hP
  have hTrace : ChainExecution sources initial (6*initial.indices 0+47+ticks) done := by
    simpa only [NLARootSeedFlatVectorPreparation.preparationSources,
      NLARootSeedFlatVectorExecution.normalizationSources,sources,List.cons_append,List.nil_append] using
      NLARootSeedTriangularJoin.chain_append hTraceP _ done _ hTraceN
  exact ⟨6*initial.indices 0+47+ticks,{done with pc:=size},chain_executes hTrace hp,
    program_halted _ rfl,rfl,clock_bound _ _ hClock,result_pc_transfer hN size⟩

theorem exists_fixed_flat_vector :
    ∃ p : Program,∀ initial : MachineState,initial.pc=0 → 1 ≤ initial.indices 0 →
      ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
        ticks ≤ 100*initial.indices 0+300 ∧ Result initial final := by
  refine ⟨flatVectorProgram,?_⟩
  intro initial hp hn
  obtain ⟨ticks,final,he,hh,_,ht,h⟩:=flatVectorProgram_correct initial hp hn
  exact ⟨ticks,final,he,hh,ht,h⟩

end NLARootSeedFlatVectorRoot
end
