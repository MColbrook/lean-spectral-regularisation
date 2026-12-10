module

public import SpectralRegularisation.Implementation.FastL1TreeInsertGuideWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryRankWork
public import SpectralRegularisation.Implementation.FastL1KeyLabelOrderWork
public import SpectralRegularisation.Implementation.FastL1TreeParentLoopDataWork

@[expose] public section

/-! The actual stored-boundary comparison chooses the unique child
containing the queried original point's sorted rank. The ordering facts
are later derived from the actual record sorter and original labels. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertRank
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape
  NLAFastL1TreeNodes NLAFastL1TreeBoundaryData NLAFastL1TreeBoundaryRank NLAFastL1KeyLabelOrder
  NLAFastL1TreeParentLoopData NLAFastL1TreeInsertProgram NLAFastL1TreeInsertCompare NLAFastL1TreeInsertGuide

theorem go_left_iff_rank (xs : List Record) (hOrder : xs.Pairwise Earlier)
    (d row h g treeBase : ℕ) (s : MachineState) (hr : row<2^d)
    (hg : g∈leaves xs.length row (h+1))
    (hBase : s.indices 114500=treeBase) (hNode : s.indices 114502=nodeIndex d row)
    (hKey : s.registers 14=key (xs.getD g defaultRecord))
    (hLabel : s.registers 7=label (xs.getD g defaultRecord))
    (hBoundaries : Boundaries (2^(d+(h+1))) xs treeBase 0 s.memory) :
    goLeft s ↔ g∈leaves xs.length (2*row) h := by
  have hG:=(mem_leaves xs.length row (h+1) g).mp hg
  have hLStart : (2*row)*2^h=row*2^(h+1):=by rw [pow_succ];ring
  have hRStart : (2*row+1)*2^h=row*2^(h+1)+2^h:=by rw [pow_succ];ring
  have hWidth:=power_positive h
  have hLeftValid : (2*row)*2^h<xs.length:=by rw [hLStart];omega
  have hInternal : nodeIndex d row<2^(d+(h+1))-1:=
    (internal_iff (d+(h+1)) d row (by omega) hr).mpr (by omega)
  have hChildTop : 2*nodeIndex d row+1<2*2^(d+(h+1))-1:=
    (child_in_bounds (d+(h+1)) (nodeIndex d row) hInternal).2.2.1
  let last:=min xs.length ((2*row+1)*2^h)-1
  have hMax : nodeRecord (2^(d+(h+1))) xs (2*nodeIndex d row+1)=some (xs.getD last defaultRecord):=by
    rw [left_child]
    have hExp : d+(h+1)=(d+1)+h:=by omega
    rw [hExp,node_rank (d+1) (2*row) h xs (child_rows d row hr).1,if_pos hLeftValid]
  have hLeft:=hBoundaries (2*nodeIndex d row+1) (by omega) hChildTop
  rw [hMax] at hLeft
  have hWords : s.memory (treeBase+9*(2*nodeIndex d row+1))=1 ∧
      s.memory (treeBase+9*(2*nodeIndex d row+1)+1)=key (xs.getD last defaultRecord) ∧
      s.memory (treeBase+9*(2*nodeIndex d row+1)+2)=label (xs.getD last defaultRecord):=hLeft
  have hCompare : goLeft s ↔ Before (xs.getD g defaultRecord) (xs.getD last defaultRecord):=by
    simp [goLeft,hBase,hNode,hWords.1,hWords.2.1,hWords.2.2,hKey,hLabel,Before]
  have hLast : last<xs.length:=by
    dsimp [last]
    rw [hRStart]
    omega
  rw [hCompare,before_iff_rank_le xs hOrder g last defaultRecord hG.1 hLast,mem_leaves]
  rw [hLStart]
  dsimp [last]
  rw [hRStart]
  omega

theorem guide_child (xs : List Record) (hOrder : xs.Pairwise Earlier)
    (d row h g treeBase : ℕ) (s : MachineState) (hr : row<2^d)
    (hg : g∈leaves xs.length row (h+1))
    (hBase : s.indices 114500=treeBase) (hNode : s.indices 114502=nodeIndex d row)
    (hKey : s.registers 14=key (xs.getD g defaultRecord))
    (hLabel : s.registers 7=label (xs.getD g defaultRecord))
    (hBoundaries : Boundaries (2^(d+(h+1))) xs treeBase 0 s.memory) :
    ∃ childRow,childRow<2^(d+1) ∧
      (guideOutput s).indices 114502=nodeIndex (d+1) childRow ∧
      g∈leaves xs.length childRow h := by
  have hIff:=go_left_iff_rank xs hOrder d row h g treeBase s hr hg hBase hNode hKey hLabel hBoundaries
  by_cases hL : goLeft s
  · refine ⟨2*row,(child_rows d row hr).1,?_,hIff.mp hL⟩
    rw [guide_target,if_pos hL,hNode,left_child]
  · have hNot : g∉leaves xs.length (2*row) h:=fun h=>hL (hIff.mpr h)
    have hRight : g∈leaves xs.length (2*row+1) h:=by
      rw [leaves_partition] at hg
      exact (Finset.mem_union.mp hg).resolve_left hNot
    refine ⟨2*row+1,(child_rows d row hr).2,?_,hRight⟩
    rw [guide_target,if_neg hL,hNode,right_child]

end NLAFastL1TreeInsertRank
end
