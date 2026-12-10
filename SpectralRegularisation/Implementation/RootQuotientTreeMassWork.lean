module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork

@[expose] public section

/-! Aggregate geometry for the proposed traversal. Reuses independently
reviewed Shape27 identities with zero repeated proof credit. This file proves
finite sums only; it does not assert an executed DFS or a runtime bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientTraversalCost
open scoped BigOperators
open NLAQuotientProductBFSShape

def totalNodes (h : ℕ) : ℕ :=
  ∑d ∈ Finset.range (depth h+1),levelNodes h d

def nodeMass (h : ℕ) : ℕ :=
  ∑d ∈ Finset.range (depth h+1),levelNodes h d*2^(levelExponent h d)

theorem geometric_four_bound (d : ℕ) :
    (∑j ∈ Finset.range (d+1),4^j) ≤ 2*4^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2*4^d+4^(d+1) := add_le_add ih le_rfl
      _ ≤ 2*4^(d+1) := by
        rw [pow_succ]
        omega

theorem depth_square_bound (h : ℕ) : 4^(depth h) ≤ (h+1)^2 := by
  calc
    4^(depth h)=(2^(depth h))*(2^(depth h)) := by
      rw [←mul_pow]
      rfl
    _ ≤ (h+1)*(h+1) := Nat.mul_le_mul (depth_power_le h) (depth_power_le h)
    _ = (h+1)^2 := by ring

theorem node_mass_formula (h : ℕ) :
    nodeMass h=(∑d ∈ Finset.range (depth h+1),4^d)*2^h := by
  unfold nodeMass
  calc
    _ = ∑d ∈ Finset.range (depth h+1),4^d*2^h := by
      apply Finset.sum_congr rfl
      intro d hd
      exact level_mass h d (by have hh:=Finset.mem_range.mp hd; omega)
    _ = _ := by rw [Finset.sum_mul]

theorem node_mass_bound (h : ℕ) : nodeMass h ≤ 2*2^h*(h+1)^2 := by
  rw [node_mass_formula]
  calc
    _ ≤ (2*4^(depth h))*2^h :=
      Nat.mul_le_mul_right (2^h) (geometric_four_bound (depth h))
    _ = (2*2^h)*4^(depth h) := by ring
    _ ≤ (2*2^h)*(h+1)^2 := Nat.mul_le_mul_left (2*2^h) (depth_square_bound h)

theorem total_nodes_le_mass (h : ℕ) : totalNodes h ≤ nodeMass h := by
  unfold totalNodes nodeMass
  apply Finset.sum_le_sum
  intro d hd
  have hpos : 0 < 2^(levelExponent h d) := pow_pos (by decide) _
  have hone : 1 ≤ 2^(levelExponent h d) := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (levelNodes h d) hone

theorem total_nodes_bound (h : ℕ) : totalNodes h ≤ 2*2^h*(h+1)^2 :=
  (total_nodes_le_mass h).trans (node_mass_bound h)

end NLARootQuotientTraversalCost
end
