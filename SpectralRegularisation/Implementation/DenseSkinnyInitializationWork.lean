module

public import SpectralRegularisation.Implementation.DenseSkinnyGeometryWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyInitialization
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLADenseSkinnyProgram NLADenseSkinnySetup NLAMatrixMemoryRefinement

theorem readSkinny_zero (memory : ℕ → ℝ) (base rows columns : ℕ)
    (hWords : ∀ j < 2*rows*columns, memory (base+j) = 0) :
    NLADenseSkinnyTileInputs.readSkinny memory base rows columns = 0 := by
  ext r c
  have hIndex := NLARectangularTileGeometry.rectangular_index_lt rows columns r.val c.val r.isLt c.isLt
  have h0 := hWords (2*(r.val*columns+c.val)) (by nlinarith only [hIndex])
  have h1 := hWords (2*(r.val*columns+c.val)+1) (by nlinarith only [hIndex])
  apply Complex.ext
  · simpa [NLADenseSkinnyTileInputs.readSkinny,NLAThinTileInputs.readLeft,
      NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address] using h0
  · simpa [NLADenseSkinnyTileInputs.readSkinny,NLAThinTileInputs.readLeft,
      NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,Nat.add_assoc] using h1

def cacheIndices : List ℕ := [1600,1601,1602,1603,1604,1605,1607,1608,1609,1610,1611,1612,1617]

theorem cache_transfer {n w a b out : ℕ} {s t : MachineState} (h : Caches n w a b out s)
    (hi : ∀ i, i ∈ cacheIndices → t.indices i = s.indices i) : Caches n w a b out t := by
  refine ⟨?_,(hi 1605 (by decide)).trans h.fresh,(hi 1607 (by decide)).trans h.leftTile,
    (hi 1608 (by decide)).trans h.rightTile,(hi 1609 (by decide)).trans h.outputTile,
    (hi 1610 (by decide)).trans h.capacity,(hi 1611 (by decide)).trans h.count,
    (hi 1612 (by decide)).trans h.one,(hi 1617 (by decide)).trans h.zero⟩
  exact h.toRawInputs.transfer (by intro i hlo hhi;exact hi i (by simp [cacheIndices];omega))

def capacitySources : List Program := [NLANaturalTileCover.coverProgram,program layoutArguments]

theorem capacity_trace (n w a b out : ℕ) (hw : 0 < w) (s : MachineState)
    (h : RawInputs n w a b out s) (hFresh : s.indices 1056 = freshBase n w a b out) (hz : s.indices 1617 = 0) :
    ∃ final, ChainExecution capacitySources s (3*NLAThinProductBlocking.blockCount n w+19) final ∧
      Caches n w a b out final ∧ final.indices 0 = 2*paddedOrder n w*w ∧
      final.indices 16 = freshBase n w a b out ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) := by
  let count := NLAThinProductBlocking.blockCount n w
  let capacity : MachineState := {NLANaturalTileCover.loopState {s with pc := 0} w count with pc := 6}
  have heCapacity : execute NLANaturalTileCover.coverProgram (3*count+4) {s with pc := 0} = some capacity := by
    rw [show 3*count+4 = 3+(3*count+1) by omega,execute_add,NLANaturalTileCover.setup_execute w _ rfl,Option.bind_some]
    exact NLANaturalTileCover.loop_execute n w count 0 hw {s with pc := 0} h.n_eq h.w_eq (by omega)
  have hhCapacity : Halted NLANaturalTileCover.coverProgram capacity := rfl
  have hCapN : capacity.indices 1610 = paddedOrder n w := by simp [capacity,NLANaturalTileCover.loopState,paddedOrder,count]
  have hCapM : capacity.indices 1611 = count := by simp [capacity,NLANaturalTileCover.loopState]
  have hCapOne : capacity.indices 1612 = 1 := by simp [capacity,NLANaturalTileCover.loopState]
  have hiCapacity (i : ℕ) (hi : i ∉ [1610,1611,1612]) : capacity.indices i = s.indices i := by
    simp_all [capacity,NLANaturalTileCover.loopState]
  have hCapFresh : capacity.indices 1056 = freshBase n w a b out := (hiCapacity 1056 (by decide)).trans hFresh
  have hCapZero : capacity.indices 1617 = 0 := (hiCapacity 1617 (by decide)).trans hz
  have hRaw : RawInputs n w a b out capacity := h.transfer (by intro i hlo hhi;exact hiCapacity i (by simp;omega))
  let final := run layoutArguments {capacity with pc := 0}
  obtain ⟨heLayout,hhLayout,hpLayout⟩ := program_correct layoutArguments {capacity with pc := 0} rfl
  have hiLayout (i : ℕ) (hi : i ∉ [1605,1620,1621,1622,1607,1623,1608,1609,0,16]) : final.indices i = capacity.indices i := by
    apply run_index_outside
    simp_all [layoutArguments,destination]
  have hRawFinal := hRaw.transfer (by intro i hlo hhi;exact hiLayout i (by simp;omega))
  have hCaches : Caches n w a b out final := by
    refine ⟨hRawFinal,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [final,layoutArguments,run,applyAssignment,value,destination,hCapN,hCapM,hCapOne,hCapFresh,hCapZero,
        hRaw.w_eq,paddedOrder,tileA,tileB,tileC,count,Nat.mul_assoc] <;> ring
  have hArgs : final.indices 0 = 2*paddedOrder n w*w ∧ final.indices 16 = freshBase n w a b out := by
    simp [final,layoutArguments,run,applyAssignment,value,destination,hCapN,hCapFresh,hCapZero,hRaw.w_eq,Nat.mul_assoc] <;> ring
  have hTail := ChainExecution.cons (program layoutArguments) [] capacity final final 13 0 heLayout hhLayout (ChainExecution.nil final)
  have hAll := ChainExecution.cons NLANaturalTileCover.coverProgram _ s capacity final (3*count+4) _ heCapacity hhCapacity hTail
  refine ⟨final,?_,hCaches,hArgs.1,hArgs.2,?_,?_,?_⟩
  · simpa only [capacitySources,count,show 3*count+4+1+(13+1+0) = 3*count+19 by omega] using hAll
  · exact run_memory _ _
  · exact run_reals _ _
  · intro i hi
    exact (hiLayout i (by simp;omega)).trans (hiCapacity i (by simp;omega))

/-- Complete charged initialization: compute raw ends/maximum/least covering
multiple and every address, write the whole padded output to zero, and set
both loop counters. No initialized memory or dimension/layout witness input. -/
theorem initialization_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out : ℕ) (hw : 0 < w) (s : MachineState) (h : RawInputs n w a b out s) (hz : s.indices 1617 = 0) :
    ∃ ticks final, ChainExecution (sources scheme 2) s ticks final ∧
      ticks ≤ 8*paddedOrder n w*w+3*NLAThinProductBlocking.blockCount n w+44 ∧
      Caches n w a b out final ∧ final.indices 1613 = 0 ∧ final.indices 1614 = 0 ∧
      NLADenseSkinnyTileInputs.readSkinny final.memory (freshBase n w a b out) (paddedOrder n w) w = 0 ∧
      (∀ x, x < freshBase n w a b out ∨ freshBase n w a b out+2*paddedOrder n w*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tAllocate,allocated,hAllocate,htAllocate,hRaw,hFresh,hZero,hmAllocate,hrAllocate,hiAllocate⟩ := allocation_trace n w a b out s h hz
  obtain ⟨prepared,hPrepare,hCaches,hCount,hBase,hmPrepare,hrPrepare,hiPrepare⟩ := capacity_trace n w a b out hw allocated hRaw hFresh hZero
  obtain ⟨tZero,zeroed,heZero,hhZero,hpZero,htZero,hWords,hmZero,hZeroCount,hPointer,hiZero,hrZero⟩ :=
    NLAMemoryZero.zeroProgram_correct (2*paddedOrder n w*w) (freshBase n w a b out)
      {prepared with pc := 0} rfl hCount hBase
  have hZeroCaches := cache_transfer hCaches (by intro i hi;exact hiZero i (by simp [cacheIndices] at hi;omega))
  let final := run loopArguments {zeroed with pc := 0}
  obtain ⟨heLoop,hhLoop,hpLoop⟩ := program_correct loopArguments {zeroed with pc := 0} rfl
  have hiLoop (i : ℕ) (hi : i ≠ 1613) (hi' : i ≠ 1614) : final.indices i = zeroed.indices i := by
    apply run_index_outside
    simp [loopArguments,destination,hi,hi']
  have hFinalCaches := cache_transfer hZeroCaches (by intro i hi;apply hiLoop <;> simp [cacheIndices] at hi <;> omega)
  have hLoopCounters : final.indices 1613 = 0 ∧ final.indices 1614 = 0 := by
    simp [final,loopArguments,run,applyAssignment,value,destination]
  have hmLoop : final.memory = zeroed.memory := run_memory _ _
  have hrLoop : final.registers = zeroed.registers := run_reals _ _
  have hTail := ChainExecution.cons (program loopArguments) [] zeroed final final 2 0 heLoop hhLoop (ChainExecution.nil final)
  have hZeroTail := ChainExecution.cons NLAMemoryZero.zeroProgram _ prepared zeroed final tZero _ heZero hhZero hTail
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append hAllocate hPrepare) hZeroTail
  refine ⟨(tAllocate+(3*NLAThinProductBlocking.blockCount n w+19))+(tZero+1+(2+1+0)),final,?_,?_,
    hFinalCaches,hLoopCounters.1,hLoopCounters.2,?_,?_,?_,?_⟩
  · simpa only [sources,allocationSources,capacitySources,List.append_assoc,List.cons_append,List.nil_append] using hAll
  · nlinarith only [htAllocate,htZero]
  · apply readSkinny_zero
    intro j hj
    rw [hmLoop]
    exact hWords j hj
  · intro x hx
    exact (congrFun hmLoop x).trans ((hmZero x hx).trans ((congrFun hmPrepare x).trans (congrFun hmAllocate x)))
  · intro i hi
    exact (hiLoop i (by omega) (by omega)).trans ((hiZero i (by omega)).trans ((hiPrepare i hi).trans (hiAllocate i hi)))
  · intro i hi
    exact (congrFun hrLoop i).trans ((hrZero i (by omega)).trans ((congrFun hrPrepare i).trans (congrFun hrAllocate i)))

end NLADenseSkinnyInitialization

