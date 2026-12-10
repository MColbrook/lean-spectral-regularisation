module

public import SpectralRegularisation.Implementation.FastL1TreePrefixLeafWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalEmptyWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalLeftWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalRightWork

@[expose] public section

/-! Exact executed prefix minimum through an arbitrary remaining height.
The induction measure and sorted rank sets are proof history; the fixed
code branches only on its stored flags, keys and child indices. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1KeyLabelOrder
  NLAFastL1TreeShape NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1TreePrefixProgram
  NLAFastL1TreePrefixMetadata NLAFastL1TreePrefixMath NLAFastL1MinimumAccumulatorCorrect
  NLAFastL1TreePrefixLeaf NLAFastL1TreePrefixInternalEmpty NLAFastL1TreePrefixInternalLeft
  NLAFastL1TreePrefixInternalRight

theorem prefix_suffix_correct (remaining D treeBase q d row : ℕ) (qKey : ℝ)
    (xs : List Record) (labels : ℕ → ℕ) (f : ℕ → ℝ) (active S : Finset ℕ) (s : MachineState)
    (hDepth : d+remaining=D) (hp : s.pc=6) (hP : Params D treeBase q qKey s)
    (hIndex : s.indices 114602=nodeIndex d row) (hr : row<2^d) (hOrder : xs.Pairwise Earlier)
    (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory) (hOld : MinimumAt s 12 13 f S) :
    ∃ ticks final,execute prefixProgram ticks s=some final ∧ Halted prefixProgram final ∧
      MinimumAt final 12 13 f (S∪activePrefix xs row remaining labels active q qKey) ∧
      final.memory=s.memory ∧ ticks ≤ 41*remaining+37 := by
  induction remaining generalizing d row S s with
  | zero =>
    have hEq : d=D:=by omega
    subst d
    obtain ⟨t,final,he,hh,hMin,hMem,ht⟩:=leaf_correct D treeBase row q qKey xs labels f active S s
      hp hP hIndex hr hOrder hBound hFull hOld
    exact ⟨t,final,he,hh,hMin,hMem,by omega⟩
  | succ h ih =>
    by_cases hStart : (2*row)*2^h<xs.length
    · by_cases hAbove : qKey<key (xs.getD (lastRank xs (2*row) h) NLAFastL1TreeNodes.defaultRecord)
      · obtain ⟨c,hStep,hpc,hPC,hIdx,hMin,hSet,hMemory⟩:=left_step D treeBase q d row h qKey xs labels f active S s
          hp hP hIndex hDepth hr hBound hOrder hOld hStart hAbove
        have hBoundC : Boundaries (2^D) xs treeBase 0 c.memory:=by rw [hMemory];exact hBound
        have hFullC : Full D xs.length treeBase labels f active c.memory:=by rw [hMemory];exact hFull
        obtain ⟨tr,final,hRest,hHalt,hMinFinal,hMemFinal,ht⟩:=
          ih (d+1) (2*row) S c (by omega) hpc hPC hIdx (child_rows d row hr).1 hBoundC hFullC hMin
        refine ⟨13+tr,final,?_,hHalt,?_,hMemFinal.trans hMemory,by omega⟩
        · rw [execute_add,hStep,Option.bind_some]
          exact hRest
        · simpa only [hSet] using hMinFinal
      · obtain ⟨ti,c,hStep,hpc,hPC,hIdx,hMin,hSet,hMemory,htI⟩:=right_step D treeBase q d row h qKey xs labels f active S s
          hp hP hIndex hDepth hr hBound hOrder hFull hOld hStart hAbove
        have hBoundC : Boundaries (2^D) xs treeBase 0 c.memory:=by rw [hMemory];exact hBound
        have hFullC : Full D xs.length treeBase labels f active c.memory:=by rw [hMemory];exact hFull
        obtain ⟨tr,final,hRest,hHalt,hMinFinal,hMemFinal,ht⟩:=
          ih (d+1) (2*row+1) (S∪activeNode xs.length (2*row) h labels active q) c
            (by omega) hpc hPC hIdx (child_rows d row hr).2 hBoundC hFullC hMin
        refine ⟨ti+tr,final,?_,hHalt,?_,hMemFinal.trans hMemory,by omega⟩
        · rw [execute_add,hStep,Option.bind_some]
          exact hRest
        · rw [hSet]
          exact hMinFinal
    · obtain ⟨final,he,hh,hMin,hMem⟩:=empty_step D treeBase q d row h qKey xs labels f active S s
        hp hP hIndex hDepth hr hBound hOld (by omega)
      exact ⟨9,final,he,hh,hMin,hMem,by omega⟩

end NLAFastL1TreePrefixLoop
end
