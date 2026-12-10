module

public import SpectralRegularisation.Implementation.FastL1SweepDataWork

@[expose] public section

/-! Exact local arena frames for both tree meanings and original-label
outputs. The caller obtains these equalities from its actual stores and
ordinary disjoint-span arithmetic. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepArenaFrame
open NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TreeBoundaryFrames NLAFastL1TopTwoCellData
  NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1TreeShape NLAFastL1SweepOutputMath

theorem boundaries_frame (P treeBase : ℕ) (xs : List Record) (old new : ℕ → ℝ)
    (h : Boundaries P xs treeBase 0 old)
    (hAgree : ∀ a,treeBase ≤ a → a<treeBase+9*(2*P-1) → new a=old a) :
    Boundaries P xs treeBase 0 new := by
  intro i hLow hHigh
  apply boundary_of_agree old new (treeBase+9*i) _ (h i hLow hHigh)
  intro a ha hb
  exact hAgree a (by omega) (by omega)

theorem cell_frame (P treeBase i : ℕ) (old new : ℕ → ℝ) (f : ℕ → ℝ) (a b : Option ℕ)
    (hi : i<2*P-1) (h : Cell old (treeBase+9*i) f a b)
    (hAgree : ∀ x,treeBase ≤ x → x<treeBase+9*(2*P-1) → new x=old x) :
    Cell new (treeBase+9*i) f a b := by
  constructor
  · apply entry_of_agree old new (treeBase+9*i+3) f a h.1
    intro x hLow hHigh
    exact hAgree x (by omega) (by omega)
  · apply entry_of_agree old new (treeBase+9*i+6) f b h.2
    intro x hLow hHigh
    exact hAgree x (by omega) (by omega)

theorem full_frame (D n treeBase : ℕ) (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ)
    (old new : ℕ → ℝ) (h : Full D n treeBase labels f active old)
    (hAgree : ∀ a,treeBase ≤ a → a<treeBase+9*(2*2^D-1) → new a=old a) :
    Full D n treeBase labels f active new := by
  intro e he row hr
  obtain ⟨first,second,hCell,hBest⟩:=h e he row hr
  exact ⟨first,second,cell_frame (2^D) treeBase (nodeIndex e row) old new f first second
    (NLAFastL1TreeInsertLoop.node_in_tree D e row he hr) hCell hAgree,hBest⟩

theorem outputs_frame (n i base : ℕ) (labels : ℕ → ℕ) (f baseline : ℕ → ℝ)
    (candidates : ℕ → Finset ℕ) (old new : ℕ → ℝ)
    (h : Processed n i base labels f baseline candidates old)
    (hAgree : ∀ q,q<n → new (base+q)=old (base+q)) :
    Processed n i base labels f baseline candidates new := by
  intro q hq
  simpa only [hAgree q hq] using h q hq

end NLAFastL1SweepArenaFrame
end
