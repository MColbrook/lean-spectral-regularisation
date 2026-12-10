module

public import SpectralRegularisation.Implementation.FastL1TreeNodesWork

@[expose] public section

/-! Pure rank characterization of the boundary actually constructed by
the zero/leaf/parent code. It is the final valid rank in the subtree,
before any ordering property of the records is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeBoundaryRank
open NLAFastL1Record NLAFastL1TreeBoundaryData NLAFastL1TreeShape NLAFastL1TreeNodes

theorem node_rank (d row h : ℕ) (xs : List Record) (hr : row<2^d) :
    nodeRecord (2^(d+h)) xs (nodeIndex d row)=
      if row*2^h<xs.length then
        some (xs.getD (min xs.length ((row+1)*2^h)-1) defaultRecord) else none := by
  induction h generalizing d row with
  | zero =>
    simp only [Nat.add_zero,pow_zero,Nat.mul_one]
    by_cases hValid : row<xs.length
    · have hMin : min xs.length (row+1)=row+1:=min_eq_right (by omega)
      have hEnd : row+1-1=row:=by omega
      simpa only [nodeIndex,if_pos hValid,hMin,hEnd] using node_leaf (2^d) xs row hValid
    · simpa only [nodeIndex,if_neg hValid] using node_padding (2^d) xs row (by omega)
  | succ h ih =>
    have hInternal : nodeIndex d row<2^(d+(h+1))-1:=
      (internal_iff (d+(h+1)) d row (by omega) hr).mpr (by omega)
    rw [node_internal (2^(d+(h+1))) xs (nodeIndex d row) hInternal,left_child,right_child]
    have hExp : d+(h+1)=(d+1)+h:=by omega
    rw [hExp,ih (d+1) (2*row) (child_rows d row hr).1,
      ih (d+1) (2*row+1) (child_rows d row hr).2]
    have hLStart : (2*row)*2^h=row*2^(h+1):=by rw [pow_succ];ring
    have hRStart : (2*row+1)*2^h=row*2^(h+1)+2^h:=by rw [pow_succ];ring
    have hREnd : (2*row+1+1)*2^h=(row+1)*2^(h+1):=by rw [pow_succ];ring
    have hParentEnd : (row+1)*2^(h+1)=row*2^(h+1)+2^h+2^h:=by rw [pow_succ];ring
    rw [hLStart,hRStart,hREnd]
    have hWidth:=power_positive h
    by_cases hRightValid : row*2^(h+1)+2^h<xs.length
    · have hParentValid : row*2^(h+1)<xs.length:=by omega
      simp only [if_pos hRightValid,if_pos hParentValid,preferRight]
    · by_cases hParentValid : row*2^(h+1)<xs.length
      · have hMinLeft : min xs.length (row*2^(h+1)+2^h)=xs.length:=min_eq_left (by omega)
        have hMinParent : min xs.length ((row+1)*2^(h+1))=xs.length:=min_eq_left (by rw [hParentEnd];omega)
        simp only [if_neg hRightValid,if_pos hParentValid,preferRight,hMinLeft,hMinParent]
      · simp only [if_neg hRightValid,if_neg hParentValid,preferRight]

theorem node_none_iff (d row h : ℕ) (xs : List Record) (hr : row<2^d) :
    nodeRecord (2^(d+h)) xs (nodeIndex d row)=none ↔ xs.length ≤ row*2^h := by
  rw [node_rank d row h xs hr]
  split_ifs <;> simp_all

end NLAFastL1TreeBoundaryRank
end
