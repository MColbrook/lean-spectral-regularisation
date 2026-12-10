module

public import Mathlib.Data.Nat.Find
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Ghost termination/cost index of the actual repeated-addition chunk loop.
Nat.find is used only in this proof index, never as a machine instruction,
runtime input or array lookup.  The controller itself tests offset<e and adds k.
-/

namespace NLABrentKungBlockCount

theorem exists_cover (e k : ℕ) (hk : 0 < k) : ∃ b, e ≤ b*k := by
  refine ⟨e,?_⟩
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left e hk

def blockCount (e k : ℕ) : ℕ :=
  if hk : 0 < k then Nat.find (exists_cover e k hk) else 0

theorem count_covers (e k : ℕ) (hk : 0 < k) : e ≤ blockCount e k*k := by
  simp only [blockCount,dif_pos hk]
  exact Nat.find_spec (exists_cover e k hk)

theorem count_le_of_cover (e k b : ℕ) (hk : 0 < k) (hCover : e ≤ b*k) : blockCount e k ≤ b := by
  simp only [blockCount,dif_pos hk]
  exact Nat.find_min' (exists_cover e k hk) hCover

theorem before_count (e k j : ℕ) (hk : 0 < k) (hj : j < blockCount e k) : j*k < e := by
  by_contra h
  have hMin := count_le_of_cover e k j hk (by omega : e ≤ j*k)
  omega

theorem count_zero (k : ℕ) : blockCount 0 k=0 := by
  by_cases hk : 0 < k
  · have h := count_le_of_cover 0 k 0 hk (by omega)
    omega
  · simp only [blockCount,dif_neg hk]

theorem count_le_input (e k : ℕ) (hk : 0 < k) : blockCount e k ≤ e := by
  apply count_le_of_cover e k e hk
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left e hk

theorem covered_length_lt (e k : ℕ) (hk : 0 < k) : blockCount e k*k < e+k := by
  by_cases hCount : blockCount e k=0
  · simp only [hCount,Nat.zero_mul]
    omega
  · have hBefore := before_count e k (blockCount e k-1) hk (by omega)
    have hStep : blockCount e k=(blockCount e k-1)+1 := by omega
    rw [hStep,Nat.add_mul,Nat.one_mul]
    omega

end NLABrentKungBlockCount
