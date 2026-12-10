module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsRestoreWork

@[expose] public section

/-! Full fixed actual direction-product program. Its only premises are
pc0,n>=1 and the three source spans before the live frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootOldPoleDirectionProductsProgram

theorem result_pc_transfer {initial final : MachineState}
    (h : NLARootOldPoleDirectionProducts.Result initial final) (pc : ℕ) :
    NLARootOldPoleDirectionProducts.Result initial {final with pc:=pc} := by exact {h with}

theorem directionProductsProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hQ : initial.indices 91092+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute directionProductsProgram ticks initial=some final ∧
      Halted directionProductsProgram final ∧ final.pc=size ∧ ticks ≤ 300*(initial.indices 0+1)^2 ∧
      NLARootOldPoleDirectionProducts.Result initial final := by
  obtain ⟨tP,sP,hTraceP,hClockP,hP⟩:=NLARootOldPoleDirectionProductsPrelude.prelude_correct initial hp hn hY
  obtain ⟨sV,hTraceV,hV⟩:=NLARootOldPoleDirectionProductsVectors.vectors_correct initial sP hP hX hQ
  obtain ⟨done,hTraceR,hR⟩:=NLARootOldPoleDirectionProductsRestore.restore_correct initial sV hV
  let vectorTicks:=2*NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0)+14
  have hTracePV:=NLARootSeedTriangularJoin.chain_append hTraceP _ sV _ hTraceV
  have hTraceAll:=NLARootSeedTriangularJoin.chain_append hTracePV _ done _ hTraceR
  have hTrace : ChainExecution sources initial (tP+vectorTicks+27) done := by
    simpa only [NLARootOldPoleDirectionProductsPrelude.preludeSources,
      NLARootOldPoleDirectionProductsVectors.vectorSources,
      NLARootOldPoleDirectionProductsRestore.restoreSources,sources,vectorTicks,
      List.cons_append,List.nil_append] using hTraceAll
  have hClock : tP+vectorTicks+27 ≤ 300*(initial.indices 0+1)^2 := by
    apply NLARootOldPoleDirectionProductsGeometry.clock_bound
    dsimp only [vectorTicks]
    omega
  exact ⟨tP+vectorTicks+27,{done with pc:=size},chain_executes hTrace hp,
    program_halted _ rfl,rfl,hClock,result_pc_transfer hR size⟩

theorem exists_fixed_direction_products :
    ∃ p : Program,∀ initial : MachineState,initial.pc=0 → 1 ≤ initial.indices 0 →
      initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 91092+2*initial.indices 0 ≤ initial.indices 31 →
      ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
        ticks ≤ 300*(initial.indices 0+1)^2 ∧ NLARootOldPoleDirectionProducts.Result initial final := by
  refine ⟨directionProductsProgram,?_⟩
  intro initial hp hn hX hY hQ
  obtain ⟨ticks,final,he,hh,_,ht,h⟩:=directionProductsProgram_correct initial hp hn hX hY hQ
  exact ⟨ticks,final,he,hh,ht,h⟩

end NLARootOldPoleDirectionProductsRoot
end
