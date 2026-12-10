module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork

@[expose] public section

/-! Exact disjoint-span version of the existing ordinary transpose proof.
The code and clock are unchanged. The gather, round, loop and execution
proofs below are adapted from the attributed OrdinaryRectangularTranspose
work modules; their previous source-after-output guard had an unnecessary
extra column. Positive row count absorbs that column offset at each row.
No new primitive, executable evaluator or trust assumption is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnTransposeExact
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeSetup
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeCalls
  NLAOrdinaryRectangularTransposeCache

def DisjointSpan (rows cols source output : ℕ) : Prop :=
  output+2*rows*cols ≤ source ∨ source+2*rows*cols ≤ output ∧ 1 ≤ rows

theorem current_separated (rows cols source output j : ℕ) (hj : j < cols)
    (h : DisjointSpan rows cols source output) :
    rowOutput rows output j+2*rows ≤ columnSource source j ∨
      columnSource source j+2*cols*rows ≤ rowOutput rows output j := by
  rcases h with h|⟨h,hr⟩
  · left
    have hRow := Nat.mul_le_mul_left (2*rows) (Nat.succ_le_iff.mpr hj)
    dsimp [rowOutput,columnSource]
    nlinarith only [hRow,h]
  · right
    have hOffset := Nat.mul_le_mul_right (2*j) hr
    dsimp [rowOutput,columnSource]
    nlinarith only [h,hOffset]

theorem source_outside (rows cols source output j i : ℕ) (hj : j < cols) (hi : i < rows)
    (h : DisjointSpan rows cols source output) :
    (columnSource source j+2*(cols*i) < output ∨ output+2*rows*cols ≤ columnSource source j+2*(cols*i)) ∧
    (columnSource source j+2*(cols*i)+1 < output ∨ output+2*rows*cols ≤ columnSource source j+2*(cols*i)+1) := by
  obtain ⟨hLo,hHi⟩ := source_word_bounds rows cols source j i hj hi
  rcases h with h|⟨h,_⟩
  · exact ⟨Or.inr (h.trans hLo),Or.inr (by omega)⟩
  · exact ⟨Or.inl (by omega),Or.inl (hHi.trans_le h)⟩

theorem gather_exact (rows cols source output j : ℕ) (hj : j<cols)
    (hSeparate : DisjointSpan rows cols source output) (s : MachineState) (hpc : s.pc=address 3)
    (hCount : s.indices 0=rows) (hSource : s.indices 16=columnSource source j)
    (hOutput : s.indices 17=rowOutput rows output j) (hStride : s.indices 20=cols) :
    ∃ ticks final,execute transposeProgram ticks s=some final ∧ final.pc=address 4 ∧
      (∀ i<rows,complexWord final.memory (rowOutput rows output j) i=
        complexWord s.memory (columnSource source j) (cols*i)) ∧
      (∀ x,(x<rowOutput rows output j ∨ rowOutput rows output j+2*rows≤x) → final.memory x=s.memory x) ∧
      (∀ r,7≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤11*rows+9 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hWords,hMemory,hCountOut,hIndices,hRegisters,hClock⟩ :=
    gatherProgram_correct rows (columnSource source j) (rowOutput rows output j) cols
      {s with pc := 0} rfl hCount hSource hOutput hStride (by omega)
      (current_separated rows cols source output j hj hSeparate)
  exact ⟨t+1,callResult 3 4 result,
    execute_call 3 4 gatherProgram (by decide) rfl s result hpc t hRun hHalt,
    rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩


theorem round_exact (rows cols source output j : ℕ) (hj : j<cols) (hSeparate : DisjointSpan rows cols source output)
    (original s : MachineState) (hpc : s.pc=address 1) (hInv : Invariant rows cols source output original j s) :
    ∃ ticks final,execute transposeProgram ticks s=some final ∧ final.pc=address 1 ∧
      Invariant rows cols source output original (j+1) final ∧ ticks≤11*rows+21 := by
  let guarded := guardState s
  have hGuard : execute transposeProgram 1 s=some guarded := guard_execute s hpc
  have hGuardPc : guarded.pc=address 2 := by simp [guarded,guardState,hInv.counter,hInv.columnCount,hj]
  have hCacheGuard : Cache rows cols source output j guarded :=
    cache_transfer rows cols source output j hInv.toCache (fun _ _ => rfl)
  let args := prepared 2 3 gatherAssignments guarded
  have hArgsTrace : execute transposeProgram (gatherAssignments.length+1) guarded=some args :=
    setup_execution 2 3 gatherAssignments (by decide) rfl guarded hGuardPc
  have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _
  have hCacheArgs : Cache rows cols source output j args :=
    prepared_cache 2 3 rows cols source output j gatherAssignments guarded hCacheGuard (by decide)
  obtain ⟨hCount,hSource,hOutput,hStride⟩ := gather_values {guarded with pc := 0}
  obtain ⟨tg,gathered,hGather,hGatherPc,hWords,hMemory,hIndices,hRegisters,hClock⟩ :=
    gather_exact rows cols source output j hj hSeparate args rfl (hCount.trans hInv.rowCount)
      (hSource.trans hInv.currentSource) (hOutput.trans hInv.currentOutput) (hStride.trans hInv.columnCount)
  have hGatherCache : Cache rows cols source output j gathered := cache_transfer _ _ _ _ _ hCacheArgs hIndices
  let final := prepared 4 1 advanceAssignments gathered
  have hAdvance : execute transposeProgram (advanceAssignments.length+1) gathered=some final :=
    setup_execution 4 1 advanceAssignments (by decide) rfl gathered hGatherPc
  have hFinalMemory : final.memory=gathered.memory := prepared_memory _ _ _ _
  have hLocalFrame (x : ℕ) (hx : x<rowOutput rows output j ∨ rowOutput rows output j+2*rows≤x) :
      final.memory x=s.memory x := by rw [hFinalMemory,hMemory x hx,hArgsMemory]
  have hRowEnd : rowOutput rows output j+2*rows≤output+2*rows*cols := by
    have hMul := Nat.mul_le_mul_left (2*rows) (Nat.succ_le_iff.mpr hj)
    dsimp [rowOutput]
    nlinarith only [hMul]
  have hStart : output≤rowOutput rows output j := Nat.le_add_right _ _
  have hNewWords (i : ℕ) (hi : i<rows) : complexWord final.memory (rowOutput rows output j) i=
      complexWord original.memory (columnSource source j) (cols*i) := by
    rw [hFinalMemory,hWords i hi,hArgsMemory]
    obtain ⟨hRe,hIm⟩ := source_outside rows cols source output j i hj hi hSeparate
    apply Complex.ext
    · exact hInv.memoryFrame _ hRe
    · exact hInv.memoryFrame _ hIm
  have hFinalInv : Invariant rows cols source output original (j+1) final := by
    refine ⟨advance_cache rows cols source output j gathered hGatherCache,?_,?_,?_,?_⟩
    · intro c hc i hi
      by_cases hOld : c<j
      · have hSpan : rowOutput rows output c+2*rows≤rowOutput rows output j := by
          have hMul := Nat.mul_le_mul_left (2*rows) (Nat.succ_le_iff.mpr hOld)
          dsimp [rowOutput]
          nlinarith only [hMul]
        have hRead : complexWord final.memory (rowOutput rows output c) i=
            complexWord s.memory (rowOutput rows output c) i := by
          apply Complex.ext
          · exact hLocalFrame _ (Or.inl (by omega))
          · exact hLocalFrame _ (Or.inl (by omega))
        exact hRead.trans (hInv.written c hOld i hi)
      · have hC : c=j := by omega
        subst c
        exact hNewWords i hi
    · intro x hx
      apply (hLocalFrame x ?_).trans (hInv.memoryFrame x hx)
      rcases hx with h|h
      · exact Or.inl (h.trans_le hStart)
      · exact Or.inr (hRowEnd.trans h)
    · intro r hr
      exact (prepared_index _ _ _ _ _ (by simp [advanceAssignments,destination];omega)).trans
        ((hIndices r (by omega)).trans
          ((prepared_index _ _ _ _ _ (by simp [gatherAssignments,destination];omega)).trans (hInv.indexFrame r hr)))
    · intro r hr
      exact (congrFun (prepared_registers 4 1 advanceAssignments gathered) r).trans
        ((hRegisters r hr).trans ((congrFun (prepared_registers 2 3 gatherAssignments guarded) r).trans (hInv.realFrame r hr)))
  refine ⟨1+(gatherAssignments.length+1)+tg+(advanceAssignments.length+1),final,?_,rfl,hFinalInv,?_⟩
  · rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hArgsTrace,
      Option.bind_some,hGather,Option.bind_some,hAdvance]
  · simp only [gatherAssignments,advanceAssignments,List.length_cons,List.length_nil]
    omega


theorem iterate_exact (rows cols source output : ℕ) (hSeparate : DisjointSpan rows cols source output)
    (original : MachineState) :
    ∀ remaining j,j+remaining=cols → ∀ s : MachineState,s.pc=address 1 →
      Invariant rows cols source output original j s →
      ∃ ticks final,execute transposeProgram ticks s=some final ∧ final.pc=address 1 ∧
        Invariant rows cols source output original cols final ∧ ticks≤remaining*(11*rows+21) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hInv
    have hJ : j=cols := by omega
    subst j
    exact ⟨0,s,rfl,hpc,hInv,by simp⟩
  | succ remaining ih =>
    intro j hj s hpc hInv
    obtain ⟨tr,next,hRound,hNextPc,hNextInv,hRoundClock⟩ := round_exact rows cols source output j
      (by omega) hSeparate original s hpc hInv
    obtain ⟨tl,final,hLoop,hFinalPc,hFinalInv,hLoopClock⟩ := ih (j+1) (by omega) next hNextPc hNextInv
    refine ⟨tr+tl,final,?_,hFinalPc,hFinalInv,?_⟩
    · rw [execute_add,hRound,Option.bind_some,hLoop]
    · rw [Nat.succ_mul]
      omega


theorem transposeProgram_correct (rows cols source output : ℕ) (hSeparate : DisjointSpan rows cols source output)
    (s : MachineState) (hpc : s.pc=0) (hInput : Inputs rows cols source output s) :
    ∃ ticks final,execute transposeProgram ticks s=some final ∧ Halted transposeProgram final ∧
      final.pc=address 6 ∧ ticks≤transposeClock rows cols ∧ final.indices 0=rows ∧ final.indices 1=cols ∧
      final.indices 16=output ∧ final.indices 17=output+2*rows*cols ∧
      (∀ c<cols,∀ i<rows,complexWord final.memory output (rows*c+i)=complexWord s.memory source (cols*i+c)) ∧
      (∀ x,(x<output ∨ output+2*rows*cols≤x) → final.memory x=s.memory x) ∧
      (∀ r,3260≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) := by
  let ready := prepared 0 1 initialAssignments s
  have hInit : execute transposeProgram (initialAssignments.length+1) s=some ready :=
    setup_execution 0 1 initialAssignments (by decide) rfl s (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hReadyInv := initial_invariant rows cols source output s hInput
  obtain ⟨tl,done,hLoop,hDonePc,hDoneInv,hLoopClock⟩ :=
    iterate_exact rows cols source output hSeparate s cols 0 (by omega) ready rfl hReadyInv
  let guarded := guardState done
  have hGuardPc : guarded.pc=address 5 := by
    simp only [guarded,guardState,hDoneInv.counter,hDoneInv.columnCount,lt_self_iff_false,ite_false]
  let final := prepared 5 6 returnAssignments guarded
  have hReturn : execute transposeProgram (returnAssignments.length+1) guarded=some final :=
    setup_execution 5 6 returnAssignments (by decide) rfl guarded hGuardPc
  obtain ⟨hRows,hCols,hOutput,hEnd⟩ := return_values {guarded with pc := 0}
  have hMemory : final.memory=done.memory := prepared_memory _ _ _ _
  have hTrace : execute transposeProgram (initialAssignments.length+1+tl+1+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,hInit,Option.bind_some,hLoop,Option.bind_some,
      guard_execute done hDonePc,Option.bind_some,hReturn]
  refine ⟨_,final,hTrace,root_halted final rfl,rfl,?_,hRows.trans hDoneInv.rowCount,
    hCols.trans hDoneInv.columnCount,hOutput.trans hDoneInv.outputBase,hEnd.trans hDoneInv.currentOutput,
    ?_,?_,?_,?_⟩
  · unfold transposeClock
    simp only [initialAssignments,returnAssignments,List.length_cons,List.length_nil]
    omega
  · intro c hc i hi
    have hRow : complexWord done.memory (rowOutput rows output c) i=
        complexWord done.memory output (rows*c+i) := by
      simpa only [rowOutput,Nat.mul_assoc] using NLAOrdinaryRectangularTransposeExecution.complexWord_shift done.memory output (rows*c) i
    rw [hMemory,←hRow,hDoneInv.written c hc i hi]
    exact (NLAOrdinaryRectangularTransposeExecution.complexWord_shift s.memory source c (cols*i)).trans
      (congrArg (complexWord s.memory source) (Nat.add_comm c (cols*i)))
  · intro x hx
    rw [hMemory]
    exact hDoneInv.memoryFrame x hx
  · intro r hr
    exact (prepared_index _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans (hDoneInv.indexFrame r hr)
  · intro r hr
    exact (congrFun (prepared_registers 5 6 returnAssignments guarded) r).trans (hDoneInv.realFrame r hr)


end NLARootSeedColumnTransposeExact
end
