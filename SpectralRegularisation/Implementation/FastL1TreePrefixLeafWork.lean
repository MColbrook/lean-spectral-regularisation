module

public import SpectralRegularisation.Implementation.FastL1TreePrefixMetadataWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixBoundaryWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixCellWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixRouteWork
public import SpectralRegularisation.Implementation.FastL1TreeMeaningWork

@[expose] public section

/-! Executed terminal query iteration, including padding, exclusion of
the queried label, all key ties and the actual return-mode branch. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixLeaf
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1KeyLabelOrder
  NLAFastL1TreeShape NLAFastL1TreeLabelSet NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning
  NLAFastL1TreePrefixProgram NLAFastL1TreePrefixRoute NLAFastL1TreePrefixMetadata
  NLAFastL1TreePrefixMath NLAFastL1TreePrefixBoundary NLAFastL1TreePrefixCell
  NLAFastL1MinimumAccumulatorCorrect

theorem leaf_correct (D treeBase row q : ℕ) (qKey : ℝ) (xs : List Record) (labels : ℕ → ℕ)
    (f : ℕ → ℝ) (active S : Finset ℕ) (s : MachineState) (hp : s.pc=6)
    (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex D row)
    (hr : row<2^D) (hOrder : xs.Pairwise Earlier)
    (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory)
    (hOld : MinimumAt s 12 13 f S) :
    ∃ ticks final,execute prefixProgram ticks s=some final ∧ Halted prefixProgram final ∧
      MinimumAt final 12 13 f (S∪activePrefix xs row 0 labels active q qKey) ∧
      final.memory=s.memory ∧ ticks ≤ 37 := by
  have hNot : ¬s.indices 114602<s.indices 114601:=by rw [hIndex,hP.limit];simp only [nodeIndex];omega
  let a : MachineState:={s with pc:=21}
  let b:=leafReady a
  have hPre : execute prefixProgram 5 s=some b:=by
    rw [show 5=1+4 by omega,execute_add,guard_leaf s hp hNot,Option.bind_some]
    exact leaf_ready_execute a rfl hP.nine
  have hFields:=boundary_fields D treeBase D row 0 xs s.memory (by omega) hr hBound
  simp only [pow_zero,Nat.mul_one] at hFields
  have hFlag : b.registers 15=(if row<xs.length then 1 else 0):=by
    simpa [b,a,leafReady,hP.base,hIndex] using hFields.1
  have hZero : b.registers 17=0:=by simp [b,leafReady]
  have hOldB : MinimumAt b 12 13 f S:=minimum_at_frame s b 12 13 f S
    (by simp [b,a,leafReady]) (by simp [b,a,leafReady]) hOld
  by_cases hStart : row<xs.length
  · have hFlagOne : b.registers 15=1:=by rw [hFlag,if_pos hStart]
    have hBranch : execute prefixProgram 1 b=some {b with pc:=26}:=by
      simpa only [hFlagOne,zero_lt_one,if_true] using leaf_flag b rfl hZero
    let c:=leafBoundary {b with pc:=26}
    have hPreC : execute prefixProgram 8 s=some c:=by
      rw [show 8=5+(1+2) by omega,execute_add,hPre,Option.bind_some,execute_add,hBranch,Option.bind_some]
      exact leaf_boundary_execute _ rfl hP.one
    have hMax : c.registers 16=key (xs.getD (lastRank xs row 0) NLAFastL1TreeNodes.defaultRecord):=by
      simpa [c,leafBoundary,b,leafReady,a,hP.base,hIndex] using hFields.2 hStart
    have hKey : c.registers 14=qKey:=by simpa [c,leafBoundary,b,leafReady,a] using hP.point_key
    have hOldC : MinimumAt c 12 13 f S:=minimum_at_frame s c 12 13 f S
      (by simp [c,leafBoundary,b,a,leafReady]) (by simp [c,leafBoundary,b,a,leafReady]) hOld
    by_cases hAbove : qKey<key (xs.getD (lastRank xs row 0) NLAFastL1TreeNodes.defaultRecord)
    · have hReject:=leaf_reject c rfl (by rw [hKey,hMax];exact hAbove)
      have hEmpty:=active_empty xs row 0 labels active q qKey (leaf_prefix_rejected xs row qKey hStart hAbove)
      refine ⟨9,{c with pc:=61},?_,halted _ rfl,?_,rfl,by omega⟩
      · rw [show 9=8+1 by omega,execute_add,hPreC,Option.bind_some]
        exact hReject
      · simpa only [MinimumAt,hEmpty,Finset.union_empty] using hOldC
    · let ready:=queryLeaf c
      have hPrepare:=prepare_leaf_query c rfl (by rw [hKey,hMax];exact hAbove)
      have hAddress : ready.indices 114410=treeBase+9*nodeIndex D row:=by
        simp [ready,queryLeaf,c,leafBoundary,b,leafReady,a,hP.base,hIndex,hP.zero]
      have hQ : ready.registers 7=(q:ℝ):=by
        simpa [ready,queryLeaf,c,leafBoundary,b,leafReady,a] using hP.point_label
      obtain ⟨first,second,hCell,hBest⟩:=hFull D le_rfl row hr
      simp only [Nat.sub_self] at hCell hBest
      have hCellReady : NLAFastL1TopTwoCellData.Cell ready.memory (treeBase+9*nodeIndex D row) f first second:=hCell
      have hOldReady : MinimumAt ready 12 13 f S:=hOldC
      obtain ⟨tc,final,hCellRun,hFetch,hMin,hMem,hI,hR,hLabel,hQueryKey,ht⟩:=
        cell_accumulate_correct ready rfl _ q f S (active∩nodeLabels xs.length row 0 labels)
          first second hAddress hQ hCellReady hBest hOldReady
      have hMode : ¬final.indices 114610<final.indices 114614:=by
        rw [hI 114610 (by omega),hI 114614 (by omega)]
        simp [ready,queryLeaf,c,leafBoundary,b,leafReady,a,hP.zero]
      have hStop:=mode_halt final hFetch hMode
      have hAll : execute prefixProgram (8+3+tc+1) s=some {final with pc:=61}:=by
        rw [show 8+3+tc+1=8+(3+(tc+1)) by omega,execute_add,hPreC,Option.bind_some,
          execute_add,hPrepare,Option.bind_some,execute_add,hCellRun,Option.bind_some]
        exact hStop
      have hRanks:=prefix_full xs hOrder row 0 qKey (by simpa using hStart) (le_of_not_gt hAbove)
      have hActive:=active_full xs row 0 labels active q qKey hRanks
      refine ⟨8+3+tc+1,{final with pc:=61},hAll,halted _ rfl,?_,hMem,by omega⟩
      rw [hActive]
      exact hMin
  · have hFlagZero : b.registers 15=0:=by rw [hFlag,if_neg hStart]
    have hBranch : execute prefixProgram 1 b=some {b with pc:=61}:=by
      simpa only [hFlagZero,lt_self_iff_false,if_false] using leaf_flag b rfl hZero
    have hEmpty:=active_empty xs row 0 labels active q qKey (prefix_empty xs row 0 qKey (by simpa using hStart))
    refine ⟨6,{b with pc:=61},?_,halted _ rfl,?_,rfl,by omega⟩
    · rw [show 6=5+1 by omega,execute_add,hPre,Option.bind_some]
      exact hBranch
    · simpa only [MinimumAt,hEmpty,Finset.union_empty] using hOldB

end NLAFastL1TreePrefixLeaf
end
