module

public import SpectralRegularisation.Implementation.FastL1TreeLeafMemoryWork
public import SpectralRegularisation.Implementation.FastL1TreeParentLoopDataWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCellDataWork

@[expose] public section

/-! Joining the exact zero-arena and leaf-fill heap effects establishes
the parent builder's leaf invariant and empty dynamic cells. These are
derived intermediate facts, not additional raw-input table premises. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafInitialization
open NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TreeNodes NLAFastL1TreeLeafMemory
  NLAFastL1TreeParentLoopData NLAFastL1TopTwoCellData

theorem leaf_boundaries_of_zero (before after : ℕ → ℝ) (P treeBase : ℕ) (xs : List Record)
    (hZero : ∀ a<9*(2*P-1),before (treeBase+a)=0)
    (hMemory : after=writeLeaves before (treeBase+9*(P-1)) xs) :
    Boundaries P xs treeBase (P-1) after := by
  intro i hLo hTop
  let j:=i-(P-1)
  have hI : i=P-1+j:=by dsimp [j];omega
  have hAddress : treeBase+9*i=treeBase+9*(P-1)+9*j:=by omega
  by_cases hJ : j<xs.length
  · have hNode : nodeRecord P xs i=some (xs.getD j defaultRecord):=by
      rw [hI];exact node_leaf P xs j hJ
    rw [hNode,hMemory]
    simpa only [hAddress,defaultRecord] using writeLeaves_nth before (treeBase+9*(P-1)) xs j hJ
  · have hNode : nodeRecord P xs i=none:=by
      rw [hI];exact node_padding P xs j (by omega)
    rw [hNode]
    change after (treeBase+9*i)=0
    rw [hMemory,writeLeaves_outside _ _ _ (treeBase+9*i) (Or.inr (by omega))]
    simpa only [Nat.add_assoc] using hZero (9*i) (by omega)

theorem leaf_gap_zero (before after : ℕ → ℝ) (P treeBase : ℕ) (xs : List Record)
    (hZero : ∀ a<9*(2*P-1),before (treeBase+a)=0)
    (hMemory : after=writeLeaves before (treeBase+9*(P-1)) xs)
    (i offset : ℕ) (hi : i<2*P-1) (hLow : 3 ≤ offset) (hHigh : offset<9) :
    after (treeBase+9*i+offset)=0 := by
  have hz : before (treeBase+9*i+offset)=0:=by
    simpa only [Nat.add_assoc] using hZero (9*i+offset) (by omega)
  by_cases hLo : i<P-1
  · rw [hMemory,writeLeaves_outside _ _ _ (treeBase+9*i+offset) (Or.inl (by omega))]
    exact hz
  · let j:=i-(P-1)
    have hI : i=P-1+j:=by dsimp [j];omega
    have hAddress : treeBase+9*i+offset=treeBase+9*(P-1)+9*j+offset:=by omega
    rw [hMemory,hAddress,writeLeaves_gap before (treeBase+9*(P-1)) xs j offset hLow hHigh]
    rw [←hAddress]
    exact hz

theorem leaf_cells_of_zero (before after : ℕ → ℝ) (P treeBase : ℕ) (xs : List Record)
    (hZero : ∀ a<9*(2*P-1),before (treeBase+a)=0)
    (hMemory : after=writeLeaves before (treeBase+9*(P-1)) xs)
    (f : ℕ → ℝ) (i : ℕ) (hi : i<2*P-1) : Cell after (treeBase+9*i) f none none := by
  exact ⟨leaf_gap_zero before after P treeBase xs hZero hMemory i 3 hi (by decide) (by decide),
    leaf_gap_zero before after P treeBase xs hZero hMemory i 6 hi (by decide) (by decide)⟩

end NLAFastL1TreeLeafInitialization
end
