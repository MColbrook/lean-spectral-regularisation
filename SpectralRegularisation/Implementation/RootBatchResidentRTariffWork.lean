module

public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryFromSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open scoped BigOperators

def residentRUpper (d m b : ℕ) :=
  d*(12*m+16)+18*(d*m)+2*(d*m*(7*(26*b)+26)+4*d+m*(15*d+12)+34)+9*b+3*d+119

theorem resident_r_block_clock (d m b : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    residentRUpper d m b ≤ 800*d*m*b := by
  have dm : d*m ≤ d*m*b := Nat.le_mul_of_pos_right _ hb
  have dd : d ≤ d*m*b := (Nat.le_mul_of_pos_right _ hm).trans dm
  have mm : m ≤ d*m*b := (Nat.le_mul_of_pos_left _ hd).trans dm
  have bb : b ≤ d*m*b := Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hm)
  have one : 1 ≤ d*m*b := Nat.mul_pos (Nat.mul_pos hd hm) hb
  unfold residentRUpper
  nlinarith

/-- Each occupied block is packed once. Height is at most n and its width
times precision contributes to the already checked total precision mass. -/
theorem resident_r_total_clock {ι : Type*} [Fintype ι] (n : ℕ) (d m b : ι → ℕ)
    (hd : ∀ g, 1 ≤ d g) (hm : ∀ g, 1 ≤ m g) (hb : ∀ g, 1 ≤ b g)
    (height : ∀ g, d g ≤ n) :
    (∑ g, residentRUpper (d g) (m g) (b g)) ≤ 800*n*(∑ g, m g*b g) := by
  calc
    _ ≤ ∑ g, 800*n*(m g*b g) := by
      apply Finset.sum_le_sum
      intro g _
      calc
        _ ≤ 800*d g*m g*b g := resident_r_block_clock _ _ _ (hd g) (hm g) (hb g)
        _ ≤ 800*n*m g*b g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (height g)))
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

end NLARootBatch.TriangularPreparation
end
