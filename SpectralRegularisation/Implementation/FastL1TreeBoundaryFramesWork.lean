module

public import SpectralRegularisation.Implementation.FastL1TreeBoundaryDataWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCellDataWork

@[expose] public section

/-! Exact three-word static-boundary writes preserve every node's dynamic
top-two entries. All separation is ordinary address arithmetic at stride9. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeBoundaryFrames
open NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TopTwoCellData

theorem boundary_of_agree (before after : ℕ → ℝ) (base : ℕ) (r : Option Record)
    (h : Boundary before base r)
    (hAgree : ∀ a,base ≤ a → a<base+3 → after a=before a) : Boundary after base r := by
  cases r with
  | none => exact (hAgree base le_rfl (by omega)).trans h
  | some r => exact ⟨(hAgree base le_rfl (by omega)).trans h.1,
      (hAgree (base+1) (by omega) (by omega)).trans h.2.1,
      (hAgree (base+2) (by omega) (by omega)).trans h.2.2⟩

theorem entry_of_agree (before after : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) (r : Option ℕ)
    (h : Entry before base f r)
    (hAgree : ∀ a,base ≤ a → a<base+3 → after a=before a) : Entry after base f r := by
  cases r with
  | none => exact (hAgree base le_rfl (by omega)).trans h
  | some r => exact ⟨(hAgree base le_rfl (by omega)).trans h.1,
      (hAgree (base+1) (by omega) (by omega)).trans h.2.1,
      (hAgree (base+2) (by omega) (by omega)).trans h.2.2⟩

theorem boundary_put (memory : ℕ → ℝ) (source destination : ℕ) (r : Option Record)
    (flag key label : ℝ) (h : Boundary memory source r)
    (hSep : destination+3 ≤ source ∨ source+3 ≤ destination) :
    Boundary (put memory destination flag key label) source r := by
  apply boundary_of_agree memory _ source r h
  intro a hLow hHigh
  exact put_outside _ _ _ _ _ a (by omega)

theorem entry_put (memory : ℕ → ℝ) (source destination : ℕ) (f : ℕ → ℝ) (r : Option ℕ)
    (flag key label : ℝ) (h : Entry memory source f r)
    (hSep : destination+3 ≤ source ∨ source+3 ≤ destination) :
    Entry (put memory destination flag key label) source f r := by
  apply entry_of_agree memory _ source f r h
  intro a hLow hHigh
  exact put_outside _ _ _ _ _ a (by omega)

theorem cell_put_node (memory : ℕ → ℝ) (treeBase i j : ℕ) (f : ℕ → ℝ)
    (a b : Option ℕ) (flag key label : ℝ) (h : Cell memory (treeBase+9*i) f a b) :
    Cell (put memory (treeBase+9*j) flag key label) (treeBase+9*i) f a b := by
  exact ⟨entry_put memory (treeBase+9*i+3) (treeBase+9*j) f a flag key label h.1 (by omega),
    entry_put memory (treeBase+9*i+6) (treeBase+9*j) f b flag key label h.2 (by omega)⟩

end NLAFastL1TreeBoundaryFrames
end
