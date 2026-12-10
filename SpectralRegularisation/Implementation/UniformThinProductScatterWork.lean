module

public import SpectralRegularisation.Implementation.UniformThinProductInitializationWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductScatter
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformThinProductProgram NLAUniformThinProductSetup NLAUniformThinProductGeometry
open NLAUniformThinProductInitialization NLAMatrixMemoryRefinement

theorem tile_call_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out row column : ℕ) (s : MachineState) (h : Caches n w a b out s)
    (hRow : s.indices 1613 = row) (hColumn : s.indices 1614 = column) :
    ∃ ticks final, ChainExecution (sources scheme 6) s ticks final ∧ ticks ≤ NLAThinTileInputs.tileClock q R w+1 ∧
      Caches n w a b out final ∧ final.indices 1613 = row ∧ final.indices 1614 = column ∧
      readMatrix final.memory (tileC n w a b out) w = NLAThinProductBlocking.tileProduct
        (NLAThinTileInputs.readLeft s.memory a n w) (NLAThinTileInputs.readRight s.memory b n w) row column ∧
      (∀ x, x < tileA n w a b out ∨
        NLAUniformMatrixRoot.workspaceEnd q R w (tileA n w a b out) (tileB n w a b out) (tileC n w a b out) ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hInput : NLAThinTileInputs.Inputs n w a b (tileA n w a b out) (tileB n w a b out) (tileC n w a b out) row column {s with pc := 0} :=
    ⟨h.n_eq,h.w_eq,h.left_eq,h.right_eq,h.leftTile,h.rightTile,h.outputTile,hRow,hColumn⟩
  have hEnds := fresh_covers n w a b out
  have hOrder := tile_ordered n w a b out
  obtain ⟨ticks,final,he,hh,hp,ht,hValue,hm,hiLow,hZero,hi,hr⟩ := NLAThinTileProduct.tilePairProgram_correct scheme hq n w a b
    (tileA n w a b out) (tileB n w a b out) (tileC n w a b out) row column {s with pc := 0} rfl hInput
      (hEnds.1.trans hOrder.1) (hEnds.2.1.trans hOrder.1) hOrder.2.1.le hOrder.2.2.le
  have hFinalCaches := cache_transfer h (by
    intro i hi'
    by_cases hSpecial : i = 1617
    · subst i;exact hZero.trans h.zero.symm
    · exact hiLow i (by simp [cacheIndices] at hi';omega) (by simp [cacheIndices] at hi';omega))
  refine ⟨ticks+1,final,?_,by omega,hFinalCaches,(hiLow 1613 (by decide) (by decide)).trans hRow,
    (hiLow 1614 (by decide) (by decide)).trans hColumn,hValue,hm,hi,hr⟩
  change ChainExecution [NLAThinTileInputs.tilePairProgram scheme] s (ticks+1) final
  exact ChainExecution.cons _ [] s final final ticks 0 he hh (ChainExecution.nil final)

theorem scatter_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n w a b out row column : ℕ) (s : MachineState) (h : Caches n w a b out s)
    (hRow : s.indices 1613 = row) (hColumn : s.indices 1614 = column)
    (hR : row < NLAThinProductBlocking.blockCount n w) (hC : column < NLAThinProductBlocking.blockCount n w) :
    ∃ ticks final, ChainExecution (sources scheme 7) s ticks final ∧ ticks ≤ 32*(w*w+1)+14 ∧
      Caches n w a b out final ∧ final.indices 1613 = row ∧ final.indices 1614 = column ∧
      (∀ r c : Fin w, readBlock final.memory (freshBase n w a b out) (paddedOrder n w) w row column r c =
        readBlock s.memory (freshBase n w a b out) (paddedOrder n w) w row column r c+
          readMatrix s.memory (tileC n w a b out) w r c) ∧
      (∀ x, (∀ r < w, x < freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*r ∨
        freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*r+2*w ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1617 → final.indices i = s.indices i) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run scatterArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct scatterArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = w ∧ args.indices 20 = paddedOrder n w ∧ args.indices 16 = tileC n w a b out ∧
      args.indices 17 = freshBase n w a b out+2*(row*w*paddedOrder n w+column*w) := by
    simp [args,scatterArguments,run,applyAssignment,value,destination,h.w_eq,h.capacity,h.outputTile,h.fresh,
      hRow,hColumn,h.zero,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : i ∉ [0,20,16,1620,1621,17]) : args.indices i = s.indices i := by
    apply run_index_outside
    simp_all [scatterArguments,destination]
  let weighted : MachineState := {args with pc := 1,registers := Function.update args.registers 8 1}
  have heLiteral : execute [.literal 8 1 1,.halt] 1 {args with pc := 0} = some weighted := by
    simp [execute,step,weighted]
  have hhLiteral : Halted [.literal 8 1 1,.halt] weighted := rfl
  have hNm : w ≤ paddedOrder n w := by have hh := block_end_le n w row hR;omega
  have hOrder := tile_ordered n w a b out
  have hWindow := scatter_window_before_tiles n w a b out row column hR hC
  have hSeparate : freshBase n w a b out+2*(row*w*paddedOrder n w+column*w)+2*paddedOrder n w*w ≤ tileC n w a b out := by omega
  obtain ⟨t,final,he,hh,ht,hValue,hm,hi,hr⟩ := accumulate_block_correct w (paddedOrder n w) (tileC n w a b out)
    (freshBase n w a b out) row column {weighted with pc := 0} hNm (Or.inr hSeparate) rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2
  have hLow (i : ℕ) (hi' : 1600 ≤ i) (hi'' : i ≤ 1617) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (hiArgs i (by simp;omega))
  have hFinalCaches := cache_transfer h (by intro i hi';exact hLow i (by simp [cacheIndices] at hi';omega) (by simp [cacheIndices] at hi';omega))
  have hTail := ChainExecution.cons NLARealWeightedBlockAxpy.blockAxpyProgram [] weighted final final t 0 he hh (ChainExecution.nil final)
  have hLiteralTail := ChainExecution.cons [.literal 8 1 1,.halt] _ args weighted final 1 _ heLiteral hhLiteral hTail
  have hAll := ChainExecution.cons (program scatterArguments) _ s args final 10 _ heArgs hhArgs hLiteralTail
  refine ⟨10+1+(1+1+(t+1+0)),final,hAll,by omega,hFinalCaches,(hLow 1613 (by decide) (by decide)).trans hRow,
    (hLow 1614 (by decide) (by decide)).trans hColumn,?_,?_,hLow,?_,?_⟩
  · intro r c
    simpa [weighted,hmArgs] using hValue r c
  · intro x hx
    exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi'
    exact (hi i (by omega)).trans (hiArgs i (by simp;omega))
  · intro i hi'
    exact (hr i (by omega)).trans (by simp [weighted,show i ≠ 8 by omega,hrArgs])

end NLAUniformThinProductScatter
