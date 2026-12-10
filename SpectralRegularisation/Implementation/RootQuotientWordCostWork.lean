module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork
public import SpectralRegularisation.Implementation.RootOrdinalDecoderRootWork
public import SpectralRegularisation.Implementation.RootFFTIndexHalvingWork

@[expose] public section

/-! Finite cost inequalities for the checked ordinal and halving leaves.
No executed DFS or traversal accounting is assumed or concluded here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientTraversalCost
open scoped BigOperators
open NLAQuotientProductBFSShape

theorem ordinal_sum_bound (L : ℕ) :
    (Finset.range L).sum (fun q : ℕ => (3*q+4 : ℕ)) ≤ 4*L*L := by
  calc
    _ ≤ (Finset.range L).sum (fun _ : ℕ => (4*L : ℕ)) := by
      exact Finset.sum_le_sum fun q hq => by
        have hlt := Finset.mem_range.mp hq
        omega
    _ = 4*L*L := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
      ring

theorem parent_ordinal_cost (h : ℕ) :
    (Finset.range (transformLength h)).sum (fun q : ℕ => (3*q+4 : ℕ))
      ≤ 16*2^h := by
  calc
    _ ≤ 4*(transformLength h)*(transformLength h) := ordinal_sum_bound _
    _ = 4*((transformLength h)*(transformLength h)) := by ring
    _ ≤ 4*(4*2^h) := Nat.mul_le_mul_left 4 (transformLength_square_le h)
    _ = 16*2^h := by ring

theorem binary_push_bound (d S r : ℕ) (hS : S < 2^(d+1)) (hr : r < 2) :
    2*S+r < 2^((d+1)+1) := by
  rw [pow_succ]
  omega

theorem stack_word_bound (h S : ℕ) (hS : S < 2^(depth h+1)) :
    S < 2*(h+1) := by
  have hd := depth_power_le h
  have hp : 2^(depth h+1) ≤ 2*(h+1) := by
    rw [pow_succ]
    omega
  omega

theorem halving_word_clock_bound (h S : ℕ) (hS : S < 2*(h+1)) :
    3*(S/2)+6 ≤ 6*(h+1) := by
  omega

end NLARootQuotientTraversalCost
end
