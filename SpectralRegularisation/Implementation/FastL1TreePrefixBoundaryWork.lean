module

public import SpectralRegularisation.Implementation.FastL1TreePrefixMathWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryRankWork
public import SpectralRegularisation.Implementation.FastL1TreeParentLoopDataWork

@[expose] public section

/-! Physical boundary words are identified with the last valid sorted
rank. Empty flags and strict/non-strict comparisons determine the exact
prefix sets; no infinity or sorted-tree oracle is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixBoundary
open NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeNodes NLAFastL1TreeBoundaryData
  NLAFastL1TreeBoundaryRank NLAFastL1TreeParentLoopData NLAFastL1TreePrefixMath

theorem boundary_fields (D treeBase d row h : ℕ) (xs : List Record) (memory : ℕ → ℝ)
    (hDepth : d+h=D) (hr : row<2^d) (hData : Boundaries (2^D) xs treeBase 0 memory) :
    memory (treeBase+9*nodeIndex d row)=(if row*2^h<xs.length then 1 else 0) ∧
      (row*2^h<xs.length →
        memory (treeBase+9*nodeIndex d row+1)=key (xs.getD (lastRank xs row h) defaultRecord)) := by
  have hTop : nodeIndex d row<2*2^D-1:=by
    have hBound:=(node_bounds d row hr).2
    have hPow : 2^(d+1) ≤ 2^(D+1):=Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hPow
    omega
  have hPhysical:=hData (nodeIndex d row) (by omega) hTop
  have hModel:=node_rank d row h xs hr
  rw [hDepth] at hModel
  rw [hModel] at hPhysical
  by_cases hStart : row*2^h<xs.length
  · simp only [if_pos hStart,Boundary] at hPhysical
    exact ⟨by simp [hStart,hPhysical.1],fun _=>by simpa only [lastRank] using hPhysical.2.1⟩
  · simp only [if_neg hStart,Boundary] at hPhysical
    exact ⟨by simp [hStart,hPhysical],by omega⟩

theorem leaf_lastRank (xs : List Record) (row : ℕ) (hr : row<xs.length) : lastRank xs row 0=row := by
  have hMin : min xs.length (row+1)=row+1:=min_eq_right (by omega)
  simp [lastRank,hMin]

theorem leaf_prefix_rejected (xs : List Record) (row : ℕ) (q : ℝ) (hr : row<xs.length)
    (hAbove : q<key (xs.getD (lastRank xs row 0) defaultRecord)) :
    prefixRanks xs row 0 q=∅ := by
  rw [leaf_lastRank xs row hr] at hAbove
  ext g
  constructor
  · intro hg
    obtain ⟨hMember,hKey⟩:=Finset.mem_filter.mp hg
    have hEq : g=row:=by simpa only [leaf_singleton _ _ hr,Finset.mem_singleton] using hMember
    subst g
    exact False.elim ((not_le_of_gt hAbove) hKey)
  · intro hg
    exact False.elim (by simpa using hg)

theorem parent_prefix_empty_of_left_empty (xs : List Record) (row h : ℕ) (q : ℝ)
    (hEmpty : xs.length ≤ (2*row)*2^h) : prefixRanks xs row (h+1) q=∅ := by
  apply prefix_empty xs row (h+1) q
  have hLeft : (2*row)*2^h=row*2^(h+1):=by rw [pow_succ];ring
  simpa only [hLeft] using hEmpty

end NLAFastL1TreePrefixBoundary
end
