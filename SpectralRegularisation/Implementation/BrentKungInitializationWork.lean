module

public import SpectralRegularisation.Implementation.BrentKungLoopDataWork

@[expose] public section

noncomputable section
namespace NLABrentKungInitialization
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungBlockMemory NLABrentKungBlockProduct NLABrentKungLoopData
open NLAMatrixMemoryRefinement

theorem prepared_above (backend : UniformBackend) (b next cutoff : ℕ)
    (assignments : List Assignment) (s : MachineState)
    (hBound : ∀ a∈assignments, destination a < cutoff) :
    ∀ i, cutoff ≤ i → (prepared backend b next assignments s).indices i=s.indices i := by
  intro i hi
  apply prepared_index_frame
  intro a ha
  have h := hBound a ha
  omega

/-- Raw dimensions and addresses are cached by executed assignments; the
accumulator is actually cleared. This derives the initial loop invariant. -/
theorem initialization_trace (backend : UniformBackend) (k e a b output arena : ℕ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hK : initial.indices 0=k) (hE : initial.indices 1=e)
    (hA : initial.indices 15=a) (hB : initial.indices 16=b)
    (hOutput : initial.indices 17=output) (hArena : initial.indices 18=arena) :
    ∃ ticks final, execute (rootProgram backend) ticks initial=some final ∧
      final.pc=address backend 3 ∧ ticks ≤ 8*(k*k)+29 ∧
      LoopInvariant initial backend k e a b output arena 0 final := by
  let c := prepared backend 0 1 cacheAssignments initial
  have hCache := setup_execute backend 0 1 cacheAssignments (by decide) rfl initial
    (by simpa [address] using hpc)
  change execute (rootProgram backend) 8 initial=some c at hCache
  obtain ⟨hZero,hKc,hEc,hAc,hBc,hOc,hArc⟩ := cache_values backend initial
  have hKc' : c.indices 9000=k := hKc.trans hK
  have hEc' : c.indices 9001=e := hEc.trans hE
  have hAc' : c.indices 9002=a := hAc.trans hA
  have hBc' : c.indices 9003=b := hBc.trans hB
  have hOc' : c.indices 9004=output := hOc.trans hOutput
  have hArc' : c.indices 9005=arena := hArc.trans hArena
  let l := prepared backend 1 2 (layoutAssignments backend) c
  have hLayoutRun := setup_execute backend 1 2 (layoutAssignments backend) (by decide) rfl c rfl
  change execute (rootProgram backend) 15 c=some l at hLayoutRun
  obtain ⟨hTwo,hSquare,hWords,hLeft,hRight,hProduct,hOffset,hOne,hCount,hEnd,hZeroCount,hBase⟩ :=
    layout_values backend k arena c hKc' hArc' hZero
  have hCachePreserved : ∀ i∈[9000,9001,9002,9003,9004,9005], l.indices i=c.indices i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact prepared_index_frame backend 1 2 (layoutAssignments backend) c _
        (by simp [layoutAssignments,destination])
  have hLayout : LayoutData backend k e a b output arena l :=
    ⟨(hCachePreserved 9000 (by decide)).trans hKc',(hCachePreserved 9001 (by decide)).trans hEc',
     (hCachePreserved 9002 (by decide)).trans hAc',(hCachePreserved 9003 (by decide)).trans hBc',
     (hCachePreserved 9004 (by decide)).trans hOc',(hCachePreserved 9005 (by decide)).trans hArc',
     hSquare,hLeft,hRight,hProduct,hOne,hEnd⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hValues,hMemory,hFinalCount,hIndices,hRegisters,hClock⟩ :=
    NLAZeroWordArray.zeroProgram_correct (tileWords k) arena {l with pc := 0} rfl hZeroCount hBase
  let final := callResult backend 2 3 result
  have hCall : execute (rootProgram backend) (ticks+1) l=some final :=
    execute_call backend 2 3 NLAZeroWordArray.zeroProgram (by decide) rfl
      l result (prepared_pc backend 1 2 (layoutAssignments backend) c) ticks hRun hHalt
  have hLayoutMemory : l.memory=initial.memory :=
    (prepared_memory backend 1 2 (layoutAssignments backend) c).trans
      (prepared_memory backend 0 1 cacheAssignments initial)
  have hWordsEq : tileWords k=2*k*k := by unfold tileWords;ring
  have hMatrix : readMatrix result.memory arena k=0 := by
    apply readMatrix_zero
    intro i hi
    exact hValues i (by simpa only [hWordsEq] using hi)
  have hSlots := local_slot_bounds backend k arena
  have hLocalFrame : ∀ x, (x < arena ∨ workspaceEnd backend k arena ≤ x) →
      result.memory x=l.memory x :=
    frame_of_local l.memory result.memory arena (workspaceEnd backend k arena) arena (tileWords k)
      le_rfl (by rw [hWordsEq];omega) hMemory
  refine ⟨8+(15+(ticks+1)),final,?_,rfl,?_,?_⟩
  · rw [execute_add,hCache,Option.bind_some,execute_add,hLayoutRun,Option.bind_some]
    exact hCall
  · unfold tileWords at hClock
    omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · apply hLayout.transfer_high
      intro i hi
      exact hIndices i (by omega)
    · change result.indices 9016=0*k
      simpa only [Nat.zero_mul] using (hIndices 9016 (by decide)).trans hOffset
    · change result.indices 9018=0
      exact (hIndices 9018 (by decide)).trans hCount
    · change readMatrix result.memory arena k=_
      rw [cumulative_zero]
      exact hMatrix
    · intro x hx
      exact (hLocalFrame x hx).trans (congrFun hLayoutMemory x)
    · intro i hi
      exact (hIndices i (by omega)).trans
        ((prepared_above backend 1 2 9050 (layoutAssignments backend) c
          (by simp [layoutAssignments,destination]) i hi).trans
        (prepared_above backend 0 1 9050 cacheAssignments initial
          (by simp [cacheAssignments,destination]) i hi))
    · intro i hi
      exact (hRegisters i (by omega)).trans
        ((congrFun (prepared_registers backend 1 2 (layoutAssignments backend) c) i).trans
        (congrFun (prepared_registers backend 0 1 cacheAssignments initial) i))

end NLABrentKungInitialization
