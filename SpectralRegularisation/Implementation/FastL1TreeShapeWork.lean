module

public import SpectralRegularisation.Implementation.FastL1TreePowerWork
public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Logical intervals of the zero-based complete binary tree. Logs and
dyadic ranks occur only in this proof model: runtime child addresses are
always2*i+1 and2*i+2, and construction visits parents in decreasing order. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeShape

def nodeIndex (depth row : ℕ) : ℕ := 2^depth-1+row

def leaves (n row height : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j=>row*2^height ≤ j ∧ j<row*2^height+2^height)

theorem power_positive (d : ℕ) : 0<(2:ℕ)^d:=pow_pos (by decide) _

theorem node_bounds (d row : ℕ) (hr : row<2^d) :
    2^d-1 ≤ nodeIndex d row ∧ nodeIndex d row<2^(d+1)-1 := by
  have hp:=power_positive d
  simp only [nodeIndex,pow_succ]
  omega

theorem left_child (d row : ℕ) : 2*nodeIndex d row+1=nodeIndex (d+1) (2*row) := by
  have hp:=power_positive d
  simp only [nodeIndex,pow_succ]
  omega

theorem right_child (d row : ℕ) : 2*nodeIndex d row+2=nodeIndex (d+1) (2*row+1) := by
  have hp:=power_positive d
  simp only [nodeIndex,pow_succ]
  omega

theorem child_rows (d row : ℕ) (hr : row<2^d) :
    2*row<2^(d+1) ∧ 2*row+1<2^(d+1) := by
  rw [pow_succ]
  omega

theorem internal_iff (D d row : ℕ) (hd : d ≤ D) (hr : row<2^d) :
    nodeIndex d row<2^D-1 ↔ d<D := by
  constructor
  · intro h
    have hNe : d≠D:=by intro hEq;subst d;simp only [nodeIndex] at h;omega
    omega
  · intro h
    have hPow : 2^(d+1) ≤ 2^D:=Nat.pow_le_pow_right (by decide) (by omega)
    have hn:=node_bounds d row hr
    omega

theorem node_representation (D i : ℕ) (hi : i<2*2^D-1) :
    ∃ d row,d ≤ D ∧ row<2^d ∧ i=nodeIndex d row := by
  let d:=Nat.log 2 (i+1)
  have hPos : i+1≠0:=by omega
  have hLower : 2^d ≤ i+1:=Nat.pow_log_le_self 2 hPos
  have hUpper : i+1<2^(d+1):=Nat.lt_pow_succ_log_self (by decide) _
  have hDepth : d ≤ D:=by
    have hLt : Nat.log 2 (i+1)<D+1:=
      (Nat.log_lt_iff_lt_pow (by decide) hPos).mpr (by rw [pow_succ];omega)
    exact Nat.le_of_lt_succ hLt
  refine ⟨d,i+1-2^d,hDepth,?_,?_⟩
  · rw [pow_succ] at hUpper
    omega
  · have hp:=power_positive d
    simp only [nodeIndex]
    omega

theorem child_in_bounds (D i : ℕ) (hi : i<2^D-1) :
    i<2*i+1 ∧ i<2*i+2 ∧ 2*i+1<2*2^D-1 ∧ 2*i+2<2*2^D-1 := by omega

theorem mem_leaves (n row height j : ℕ) :
    j∈leaves n row height ↔ j<n ∧ row*2^height ≤ j ∧ j<row*2^height+2^height := by
  simp [leaves]

theorem root_leaves (n D : ℕ) (hn : n ≤ 2^D) : leaves n 0 D=Finset.range n := by
  ext j
  simp only [mem_leaves,Finset.mem_range,Nat.zero_mul,Nat.zero_add]
  omega

theorem leaves_nonempty_iff (n row h : ℕ) : (leaves n row h).Nonempty ↔ row*2^h<n := by
  have hp:=power_positive h
  constructor
  · rintro ⟨j,hj⟩
    have hmem:=(mem_leaves n row h j).mp hj
    omega
  · intro hn
    exact ⟨row*2^h,(mem_leaves n row h _).mpr ⟨hn,le_rfl,by omega⟩⟩

theorem leaf_singleton (n row : ℕ) (hr : row<n) : leaves n row 0={row} := by
  ext j
  simp only [mem_leaves,pow_zero,Nat.mul_one,Finset.mem_singleton]
  omega

theorem leaf_empty (n row : ℕ) (hr : n ≤ row) : leaves n row 0=∅ := by
  ext j
  constructor
  · intro hj
    have hm:=(mem_leaves n row 0 j).mp hj
    simp only [pow_zero,Nat.mul_one] at hm
    omega
  · intro hj
    exact False.elim (by simpa using hj)

theorem leaves_partition (n row h : ℕ) :
    leaves n row (h+1)=leaves n (2*row) h ∪ leaves n (2*row+1) h := by
  have hL : (2*row)*2^h=row*2^(h+1):=by rw [pow_succ];ring
  have hR : (2*row+1)*2^h=row*2^(h+1)+2^h:=by rw [pow_succ];ring
  have hW : 2^(h+1)=2^h+2^h:=by rw [pow_succ];omega
  ext j
  simp only [mem_leaves,Finset.mem_union,hL,hR]
  rw [hW]
  omega

theorem siblings_ordered (n row h j k : ℕ)
    (hj : j∈leaves n (2*row) h) (hk : k∈leaves n (2*row+1) h) : j<k := by
  have hR : (2*row+1)*2^h=(2*row)*2^h+2^h:=by ring
  have hJ:=(mem_leaves n (2*row) h j).mp hj
  have hK:=(mem_leaves n (2*row+1) h k).mp hk
  rw [hR] at hK
  omega

theorem siblings_disjoint (n row h : ℕ) :
    Disjoint (leaves n (2*row) h) (leaves n (2*row+1) h) := by
  apply Finset.disjoint_left.mpr
  intro j hL hR
  have h:=siblings_ordered n row h j j hL hR
  omega

theorem right_nonempty_left (n row h : ℕ) (hR : (leaves n (2*row+1) h).Nonempty) :
    (leaves n (2*row) h).Nonempty := by
  apply (leaves_nonempty_iff n (2*row) h).mpr
  have hRight:=(leaves_nonempty_iff n (2*row+1) h).mp hR
  have hLe : (2*row)*2^h ≤ (2*row+1)*2^h:=
    Nat.mul_le_mul_right (2^h) (Nat.le_succ (2*row))
  exact hLe.trans_lt hRight

end NLAFastL1TreeShape
end
