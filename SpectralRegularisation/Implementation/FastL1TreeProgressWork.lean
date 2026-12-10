module

public import SpectralRegularisation.Implementation.FastL1TreeMeaningWork
public import SpectralRegularisation.Implementation.FastL1TreeDynamicFramesWork

@[expose] public section

/-! One actual node update completes precisely one descent level. Other
nodes at that level exclude the inserted original label, so their existing
cells already have the required new-set meaning. No update table is given. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeProgress
open NLAFastL1TreeShape NLAFastL1TreeLevelMath NLAFastL1TreeLabelSet NLAFastL1TreeMeaning
  NLAFastL1TopTwo NLAFastL1TopTwoCellData NLAFastL1TreeDynamicFrames

theorem advance_progress (D n treeBase d row g : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ)
    (active : Finset ℕ) (before after : ℕ → ℝ) (a b : Option ℕ)
    (hd : d ≤ D) (hr : row<2^d) (hg : g∈leaves n row (D-d))
    (hInj : ∀ i<n,∀ j<n,labels i=labels j → i=j)
    (hOld : Progress D n treeBase labels f active (labels g) d before)
    (hCurrent : BestTwo f (active∩nodeLabels n row (D-d) labels) a b)
    (hNew : Cell after (treeBase+9*nodeIndex d row) f
      (insertBest f (labels g) a b).1 (insertBest f (labels g) a b).2)
    (hFrame : ∀ x,x<treeBase+9*nodeIndex d row+3 ∨ treeBase+9*nodeIndex d row+9 ≤ x → after x=before x) :
    Progress D n treeBase labels f active (labels g) (d+1) after := by
  intro e he other hOther
  by_cases hDepth : e=d
  · subst e
    by_cases hRow : other=row
    · subst other
      have hMem:=current_label_mem n row (D-d) g labels hg
      have hSet:=NLAFastL1TreeLabelSet.insert_inter_of_mem active (nodeLabels n row (D-d) labels) (labels g) hMem
      refine ⟨(insertBest f (labels g) a b).1,(insertBest f (labels g) a b).2,hNew,?_⟩
      simpa only [if_pos (by omega : d<d+1),hSet] using insert_best_correct hCurrent (labels g)
    · obtain ⟨c,z,hCell,hBest⟩:=hOld d he other hOther
      have hIndex : nodeIndex d other≠nodeIndex d row:=by
        intro hEq
        exact hRow (node_injective d d other row hOther hr hEq).2
      have hCellAfter:=cell_of_other_dynamic_frame before after treeBase
        (nodeIndex d other) (nodeIndex d row) f c z hCell hIndex hFrame
      have hNoLabel:=other_row_label_not_mem n row other (D-d) g labels hg (Ne.symm hRow) hInj
      have hSet:=NLAFastL1TreeLabelSet.insert_inter_of_not_mem active
        (nodeLabels n other (D-d) labels) (labels g) hNoLabel
      refine ⟨c,z,hCellAfter,?_⟩
      simpa only [lt_self_iff_false,if_false,if_pos (by omega : d<d+1),hSet] using hBest
  · obtain ⟨c,z,hCell,hBest⟩:=hOld e he other hOther
    have hIndex : nodeIndex e other≠nodeIndex d row:=by
      intro hEq
      exact hDepth (node_injective e d other row hOther hr hEq).1
    have hCellAfter:=cell_of_other_dynamic_frame before after treeBase
      (nodeIndex e other) (nodeIndex d row) f c z hCell hIndex hFrame
    have hCut : (e<d+1) ↔ e<d:=by omega
    exact ⟨c,z,hCellAfter,by simpa only [hCut] using hBest⟩

end NLAFastL1TreeProgress
end
