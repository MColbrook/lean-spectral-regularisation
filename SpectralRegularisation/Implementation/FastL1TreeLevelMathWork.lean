module

public import SpectralRegularisation.Implementation.FastL1TreeShapeWork

@[expose] public section

/-! Complete-tree uniqueness and level partitions, used to account for
the single updated node at each actual descent level. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLevelMath
open NLAFastL1TreeShape

theorem node_strict_by_depth (d e row other : ℕ) (hde : d<e)
    (hr : row<2^d) : nodeIndex d row<nodeIndex e other := by
  have hPow : 2^(d+1) ≤ 2^e:=Nat.pow_le_pow_right (by decide) (by omega)
  have hLow : 2^e-1 ≤ nodeIndex e other:=by simp only [nodeIndex];omega
  have hHigh:=(node_bounds d row hr).2
  omega

theorem node_injective (d e row other : ℕ) (hr : row<2^d) (ho : other<2^e)
    (hEq : nodeIndex d row=nodeIndex e other) : d=e ∧ row=other := by
  have hD : d=e:=by
    rcases lt_trichotomy d e with h|h|h
    · have hn:=node_strict_by_depth d e row other h hr;omega
    · exact h
    · have hn:=node_strict_by_depth e d other row h ho;omega
  refine ⟨hD,?_⟩
  subst e
  simp only [nodeIndex] at hEq
  omega

theorem same_level_ordered (n row other h i j : ℕ) (hRows : row<other)
    (hi : i∈leaves n row h) (hj : j∈leaves n other h) : i<j := by
  have hI:=(mem_leaves n row h i).mp hi
  have hJ:=(mem_leaves n other h j).mp hj
  have hMul : (row+1)*2^h ≤ other*2^h:=Nat.mul_le_mul_right (2^h) (by omega)
  have hEnd : (row+1)*2^h=row*2^h+2^h:=by ring
  rw [hEnd] at hMul
  omega

theorem same_level_disjoint (n row other h : ℕ) (hne : row≠other) :
    Disjoint (leaves n row h) (leaves n other h) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases lt_or_gt_of_ne hne with hLt|hGt
  · have hn:=same_level_ordered n row other h i i hLt hi hj
    omega
  · have hn:=same_level_ordered n other row h i i hGt hj hi
    omega

end NLAFastL1TreeLevelMath
end
