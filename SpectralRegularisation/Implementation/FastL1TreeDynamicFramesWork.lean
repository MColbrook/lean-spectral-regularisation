module

public import SpectralRegularisation.Implementation.FastL1TreeBoundaryFramesWork

@[expose] public section

/-! Updating one node's dynamic six-word region retains the complete
static boundary table and every other node's dynamic representation. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeDynamicFrames
open NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TopTwoCellData NLAFastL1TreeBoundaryFrames

theorem boundary_of_dynamic_frame (before after : ℕ → ℝ) (treeBase i j : ℕ)
    (r : Option Record) (h : Boundary before (treeBase+9*i) r)
    (hFrame : ∀ a,a<treeBase+9*j+3 ∨ treeBase+9*j+9 ≤ a → after a=before a) :
    Boundary after (treeBase+9*i) r := by
  apply boundary_of_agree before after (treeBase+9*i) r h
  intro a hLow hHigh
  exact hFrame a (by omega)

theorem cell_of_other_dynamic_frame (before after : ℕ → ℝ) (treeBase i j : ℕ)
    (f : ℕ → ℝ) (a b : Option ℕ) (h : Cell before (treeBase+9*i) f a b) (hne : i≠j)
    (hFrame : ∀ x,x<treeBase+9*j+3 ∨ treeBase+9*j+9 ≤ x → after x=before x) :
    Cell after (treeBase+9*i) f a b := by
  constructor
  · apply entry_of_agree before after (treeBase+9*i+3) f a h.1
    intro x hLow hHigh
    exact hFrame x (by omega)
  · apply entry_of_agree before after (treeBase+9*i+6) f b h.2
    intro x hLow hHigh
    exact hFrame x (by omega)

end NLAFastL1TreeDynamicFrames
end
