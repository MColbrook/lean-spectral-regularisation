module

public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalPrepareWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixCellWork

@[expose] public section

/-! Executed left descent. A left maximum strictly above the query key
excludes the entire right subtree, while every equal-key point remains
eligible through the non-strict prefix definition. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixInternalLeft
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1KeyLabelOrder
  NLAFastL1TreeShape NLAFastL1TreeParentLoopData NLAFastL1TreePrefixProgram
  NLAFastL1TreePrefixRoute NLAFastL1TreePrefixMetadata NLAFastL1TreePrefixMath
  NLAFastL1TreePrefixInternalPrepare NLAFastL1TreePrefixCell NLAFastL1MinimumAccumulatorCorrect

theorem left_step (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active S : Finset ℕ) (s : MachineState)
    (hp : s.pc=6) (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hOrder : xs.Pairwise Earlier) (hOld : MinimumAt s 12 13 f S)
    (hStart : (2*row)*2^h<xs.length)
    (hAbove : qKey<key (xs.getD (lastRank xs (2*row) h) NLAFastL1TreeNodes.defaultRecord)) :
    ∃ final,execute prefixProgram 13 s=some final ∧ final.pc=6 ∧ Params D treeBase q qKey final ∧
      final.indices 114602=nodeIndex (d+1) (2*row) ∧ MinimumAt final 12 13 f S ∧
      activePrefix xs row (h+1) labels active q qKey=activePrefix xs (2*row) h labels active q qKey ∧
      final.memory=s.memory := by
  have hPre:=boundary_execute D treeBase q d row h qKey xs s hp hP hIndex hDepth hr hBound hStart
  have hMax:=boundary_max D treeBase q d row h qKey xs s hP hIndex hDepth hr hBound hStart
  obtain ⟨hLeft,hRight,hAddress,hZero,hQ,hKey,hFlag,hValue,hMemory⟩:=boundary_values D treeBase q d row qKey s hP hIndex
  have hStep:=descend_left (boundaryState s) rfl (by rw [hKey,hMax];exact hAbove)
  let final:=leftChild (boundaryState s)
  have hAll : execute prefixProgram 13 s=some final:=by
    rw [show 13=11+2 by omega,execute_add,hPre,Option.bind_some]
    exact hStep
  have hRempty:=active_empty xs (2*row+1) h labels active q qKey
    (right_prefix_empty xs hOrder row h qKey hStart hAbove)
  refine ⟨final,hAll,rfl,params_execute hP hAll,?_,?_,?_,hMemory⟩
  · simp [final,leftChild,hLeft,hZero]
  · exact minimum_at_frame s final 12 13 f S hFlag hValue hOld
  · rw [active_partition,hRempty,Finset.union_empty]

end NLAFastL1TreePrefixInternalLeft
end
