module

public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecision
open scoped BigOperators

/-- The common term pays the dimension, radius and sign-table margins before
the exact nonnegative weight of a particular reference label is added. -/
def sharedBits (L : ℕ) : ℕ := 128 + 32*L

def recordLevel (L weight : ℕ) : ℕ :=
  NLARootRealDyadicCount.ceiling ((sharedBits L + weight : ℕ) : ℝ)

def recordBits (L weight : ℕ) : ℕ := 2^recordLevel L weight

theorem precision_bit_window (L weight : ℕ) :
    sharedBits L + weight ≤ recordBits L weight ∧
    recordBits L weight ≤ 2*(sharedBits L + weight) := by
  let target := sharedBits L + weight
  have pos : 0 < target := by dsimp [target,sharedBits]; omega
  have lower := NLARootRealDyadicCount.ceiling_spec (target : ℝ)
  change target ≤ 2 ^ NLARootRealDyadicCount.ceiling (target : ℝ) ∧ _
  constructor
  · exact_mod_cast lower
  · cases h : recordLevel L weight with
    | zero =>
      simp only [recordBits,h,pow_zero]
      omega
    | succ k =>
      have prior : k < NLARootRealDyadicCount.ceiling (target : ℝ) := by
        change k < recordLevel L weight
        omega
      have small := NLARootRealDyadicCount.ceiling_min (target : ℝ) k prior
      have small' : 2^k < target := by exact_mod_cast small
      change 2^(recordLevel L weight) ≤ 2*target
      rw [h,pow_succ]
      omega

/-- A stopped selector with total weight below n fits a uniform linear
bit budget, including labels whose individual weight is zero. -/
theorem precision_total {n L : ℕ} (weight : Fin n → ℕ) (level_pos : 1 ≤ L)
    (batch : ∑ i, weight i < n) :
    ∑ i, recordBits L (weight i) ≤ 322*n*L := by
  calc
    _ ≤ ∑ i : Fin n, 2*(sharedBits L+weight i) :=
      Finset.sum_le_sum (fun i _ => (precision_bit_window L (weight i)).2)
    _ = 2*(n*sharedBits L + ∑ i, weight i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    _ ≤ 2*(n*sharedBits L+n) := by omega
    _ ≤ _ := by
      have hn : n ≤ n*L := by simpa using Nat.mul_le_mul_left n level_pos
      unfold sharedBits
      nlinarith

end NLARootBatch.ReferencePrecision
end
