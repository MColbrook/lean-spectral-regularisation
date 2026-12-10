module

public import SpectralRegularisation.Implementation.FastL1TreeInsertMetadataWork
public import SpectralRegularisation.Implementation.FastL1TreeProgressWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCallerWork

@[expose] public section

/-! Actual address calculation and top-two update at one visited node.
The executed update establishes the new active-set meaning at this level
and preserves the complete static table, point data and all other cells. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertUpdate
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeNodes
  NLAFastL1TreeLabelSet NLAFastL1TreeMeaning NLAFastL1TreeProgress NLAFastL1TreeDynamicFrames
  NLAFastL1TopTwo NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData
  NLAFastL1TreeInsertProgram NLAFastL1TreeInsertMetadata

theorem update_node_correct (D treeBase g d row : ℕ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState)
    (hp : s.pc=5) (hMeta : Metadata D treeBase xs labels f g d row s)
    (hd : d ≤ D) (hr : row<2^d) (hg : g∈leaves xs.length row (D-d))
    (hInj : ∀ i<xs.length,∀ j<xs.length,labels i=labels j → i=j)
    (hProgress : Progress D xs.length treeBase labels f active (labels g) d s.memory) :
    ∃ ticks final,execute insertProgram ticks s=some final ∧
      insertProgram[final.pc]?=some (.indexBranchLT 114502 114501 42 59) ∧
      Metadata D treeBase xs labels f g d row final ∧
      Progress D xs.length treeBase labels f active (labels g) (d+1) final.memory ∧
      (∀ a,a<treeBase+9*nodeIndex d row+3 ∨ treeBase+9*nodeIndex d row+9 ≤ a →
        final.memory a=s.memory a) ∧ ticks ≤ 27 := by
  let prepared : MachineState:=nodeState s
  have hPrep:=node_execute s hp hMeta.nine
  have hMetaPrepared:=node_metadata hMeta
  obtain ⟨a,b,hCell,hBestRaw⟩:=hProgress d hd row hr
  have hBest : BestTwo f (active∩nodeLabels xs.length row (D-d) labels) a b:=by
    simpa only [lt_self_iff_false,if_false] using hBestRaw
  obtain ⟨t,c,hCall,hFetch,hNewCell,hOutside,hI,hReal,hPointValue,hPointLabel,hTime⟩:=
    NLAFastL1TopTwoCaller.update_in_caller header guideCode (.indexBranchLT 114502 114501 42 59)
      prepared (by simp [prepared,nodeState,header_length]) (treeBase+9*nodeIndex d row)
      f (labels g) a b (node_address hMeta) hMetaPrepared.point_value hMetaPrepared.point_label hCell
  rw [←update_embed] at hCall hFetch
  have hAll : execute insertProgram (2+t) s=some c:=by
    rw [execute_add,hPrep,Option.bind_some]
    exact hCall
  have hFoot : ∀ x,x<treeBase+9*nodeIndex d row+3 ∨ treeBase+9*nodeIndex d row+9 ≤ x →
      c.memory x=s.memory x:=hOutside
  have hBoundaries : Boundaries (2^D) xs treeBase 0 c.memory:=by
    intro i hi hTop
    exact boundary_of_dynamic_frame s.memory c.memory treeBase i (nodeIndex d row)
      (nodeRecord (2^D) xs i) (hMeta.boundaries i hi hTop) hFoot
  have hMetaFinal : Metadata D treeBase xs labels f g d row c:={
    base:=(hI 114500 (Or.inr (by decide))).trans hMetaPrepared.base
    limit:=(hI 114501 (Or.inr (by decide))).trans hMetaPrepared.limit
    index:=(hI 114502 (Or.inr (by decide))).trans hMetaPrepared.index
    zero:=(hI 114510 (Or.inr (by decide))).trans hMetaPrepared.zero
    one:=(hI 114511 (Or.inr (by decide))).trans hMetaPrepared.one
    two:=(hI 114512 (Or.inr (by decide))).trans hMetaPrepared.two
    nine:=(hI 114513 (Or.inr (by decide))).trans hMetaPrepared.nine
    point_value:=hPointValue.trans hMetaPrepared.point_value
    point_label:=hPointLabel.trans hMetaPrepared.point_label
    point_key:=(hReal 14 (by decide)).trans hMetaPrepared.point_key
    boundaries:=hBoundaries}
  have hNext:=advance_progress D xs.length treeBase d row g labels f active s.memory c.memory a b
    hd hr hg hInj hProgress hBest hNewCell hFoot
  exact ⟨2+t,c,hAll,hFetch,hMetaFinal,hNext,hFoot,by omega⟩

end NLAFastL1TreeInsertUpdate
end
