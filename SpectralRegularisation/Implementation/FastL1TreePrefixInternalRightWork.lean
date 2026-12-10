module

public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalPrepareWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixCellWork
public import SpectralRegularisation.Implementation.FastL1TreeMeaningWork

@[expose] public section

/-! Executed right descent after a complete qualifying left-subtree
query. Its original-label exclusion is performed before accumulating
the exact minimum, and the right child is selected by ordinary code. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixInternalRight
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1KeyLabelOrder
  NLAFastL1TreeShape NLAFastL1TreeLabelSet NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning
  NLAFastL1TreePrefixProgram NLAFastL1TreePrefixRoute NLAFastL1TreePrefixMetadata
  NLAFastL1TreePrefixMath NLAFastL1TreePrefixInternalPrepare NLAFastL1TreePrefixCell
  NLAFastL1MinimumAccumulatorCorrect

theorem right_step (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active S : Finset ℕ) (s : MachineState)
    (hp : s.pc=6) (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hOrder : xs.Pairwise Earlier) (hFull : Full D xs.length treeBase labels f active s.memory)
    (hOld : MinimumAt s 12 13 f S) (hStart : (2*row)*2^h<xs.length)
    (hAbove : ¬qKey<key (xs.getD (lastRank xs (2*row) h) NLAFastL1TreeNodes.defaultRecord)) :
    ∃ ticks final,execute prefixProgram ticks s=some final ∧ final.pc=6 ∧ Params D treeBase q qKey final ∧
      final.indices 114602=nodeIndex (d+1) (2*row+1) ∧
      MinimumAt final 12 13 f (S∪activeNode xs.length (2*row) h labels active q) ∧
      S∪activePrefix xs row (h+1) labels active q qKey=
        (S∪activeNode xs.length (2*row) h labels active q)∪activePrefix xs (2*row+1) h labels active q qKey ∧
      final.memory=s.memory ∧ ticks ≤ 41 := by
  have hPre:=boundary_execute D treeBase q d row h qKey xs s hp hP hIndex hDepth hr hBound hStart
  have hMax:=boundary_max D treeBase q d row h qKey xs s hP hIndex hDepth hr hBound hStart
  obtain ⟨hLeft,hRight,hAddress,hZero,hQ,hKey,hFlag,hValue,hMemory⟩:=boundary_values D treeBase q d row qKey s hP hIndex
  let ready:=queryLeft (boundaryState s)
  have hPrepare:=prepare_left_query (boundaryState s) rfl (by rw [hKey,hMax];exact hAbove)
  have hQueryAddress : ready.indices 114410=treeBase+9*nodeIndex (d+1) (2*row):=by
    simp [ready,queryLeft,hAddress,hZero]
  have hQueryLabel : ready.registers 7=(q:ℝ):=hQ
  obtain ⟨first,second,hCell,hBest⟩:=hFull (d+1) (by omega) (2*row) (child_rows d row hr).1
  have hHeight : D-(d+1)=h:=by omega
  rw [hHeight] at hBest
  have hCellReady : NLAFastL1TopTwoCellData.Cell ready.memory
      (treeBase+9*nodeIndex (d+1) (2*row)) f first second:=hCell
  have hOldReady : MinimumAt ready 12 13 f S:=minimum_at_frame s ready 12 13 f S hFlag hValue hOld
  obtain ⟨tc,c,hCellRun,hFetch,hMin,hMem,hI,hR,hLabel,hQueryKey,ht⟩:=
    cell_accumulate_correct ready rfl _ q f S (active∩nodeLabels xs.length (2*row) h labels)
      first second hQueryAddress hQueryLabel hCellReady hBest hOldReady
  have hMode : c.indices 114610<c.indices 114614:=by
    rw [hI 114610 (by omega),hI 114614 (by omega)]
    simp [ready,queryLeft,hZero]
  have hStep:=mode_right c hFetch hMode
  let final:=rightChild c
  have hAll : execute prefixProgram (11+3+tc+2) s=some final:=by
    rw [show 11+3+tc+2=11+(3+(tc+2)) by omega,execute_add,hPre,Option.bind_some,
      execute_add,hPrepare,Option.bind_some,execute_add,hCellRun,Option.bind_some]
    exact hStep
  have hRanks:=prefix_full xs hOrder (2*row) h qKey hStart (le_of_not_gt hAbove)
  have hLeftPrefix:=active_full xs (2*row) h labels active q qKey hRanks
  refine ⟨11+3+tc+2,final,hAll,rfl,params_execute hP hAll,?_,hMin,?_,hMem,by omega⟩
  · change c.indices 114604+c.indices 114610=nodeIndex (d+1) (2*row+1)
    rw [hI 114604 (by omega),hI 114610 (by omega)]
    simp [ready,queryLeft,hRight,hZero]
  · rw [active_partition,hLeftPrefix]
    exact (Finset.union_assoc _ _ _).symm

end NLAFastL1TreePrefixInternalRight
end
