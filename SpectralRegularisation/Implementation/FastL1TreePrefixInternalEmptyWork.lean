module

public import SpectralRegularisation.Implementation.FastL1TreePrefixInternalPrepareWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixCellWork

@[expose] public section

/-! Executed empty-left termination. Contiguous valid sorted ranks imply
the entire pending parent interval is empty, so padding cannot leak a
false candidate into the minimum. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixInternalEmpty
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeParentLoopData
  NLAFastL1TreePrefixProgram NLAFastL1TreePrefixRoute NLAFastL1TreePrefixMetadata
  NLAFastL1TreePrefixBoundary NLAFastL1TreePrefixInternalPrepare NLAFastL1TreePrefixCell
  NLAFastL1MinimumAccumulatorCorrect

theorem empty_step (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active S : Finset ℕ) (s : MachineState)
    (hp : s.pc=6) (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hOld : MinimumAt s 12 13 f S) (hEmpty : xs.length ≤ (2*row)*2^h) :
    ∃ final,execute prefixProgram 9 s=some final ∧ Halted prefixProgram final ∧
      MinimumAt final 12 13 f (S∪activePrefix xs row (h+1) labels active q qKey) ∧
      final.memory=s.memory := by
  have hPre:=first_execute D treeBase q d row qKey s hp hP hIndex (by omega) hr
  have hFlag : (firstState s).registers 15=0:=by
    rw [first_flag D treeBase q d row h qKey xs s hP hIndex hDepth hr hBound,if_neg (by omega)]
  have hStep : execute prefixProgram 1 (firstState s)=some {firstState s with pc:=61}:=by
    simpa only [hFlag,lt_self_iff_false,if_false] using internal_flag (firstState s) rfl (first_zero s)
  have hOldReady : MinimumAt (firstState s) 12 13 f S:=minimum_at_frame s (firstState s) 12 13 f S
    (by simp [firstState,internalReady]) (by simp [firstState,internalReady]) hOld
  have hPending:=active_empty xs row (h+1) labels active q qKey
    (parent_prefix_empty_of_left_empty xs row h qKey hEmpty)
  refine ⟨{firstState s with pc:=61},?_,halted _ rfl,?_,rfl⟩
  · rw [show 9=8+1 by omega,execute_add,hPre,Option.bind_some]
    exact hStep
  · simpa only [MinimumAt,hPending,Finset.union_empty] using hOldReady

end NLAFastL1TreePrefixInternalEmpty
end
