module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCacheWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeRound
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeSetup
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeCalls NLAOrdinaryRectangularTransposeCache

theorem round (rows cols source output j : ℕ) (hj : j<cols) (hSeparate : Separated rows cols source output)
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
    gather_trace rows cols source output j hj hSeparate args rfl (hCount.trans hInv.rowCount)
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
    obtain ⟨hRe,hIm⟩ := source_outside_output rows cols source output j i hj hi hSeparate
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

end NLAOrdinaryRectangularTransposeRound
