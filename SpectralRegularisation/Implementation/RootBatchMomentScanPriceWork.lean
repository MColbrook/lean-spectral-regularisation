module

public import SpectralRegularisation.Implementation.RootBatchMomentAllColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- Natural decoding is charged only for original low labels and actual
neighborhood row positions, both strictly below the low dimension. -/
theorem moment_gather_fee_bound (m k : ℕ) (labels positions : ℕ→ℕ)
    (labelBound : ∀ i,i<m → labels i<k) (positionBound : ∀ i,i<m → positions i<k) :
    (∑ i∈Finset.range m,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))≤
      m*(65+22*Nat.clog 2 (k+1)) := by
  calc
    _ ≤ ∑ _i∈Finset.range m,(65+22*Nat.clog 2 (k+1)) := by
      apply Finset.sum_le_sum
      intro i inside
      have hi:=Finset.mem_range.mp inside
      have l:=Nat.clog_mono_right 2 (show labels i+1≤k+1 by have:=labelBound i hi;omega)
      have p:=Nat.clog_mono_right 2 (show positions i+1≤k+1 by have:=positionBound i hi;omega)
      omega
    _ = _ := by simp
theorem all_moment_columns_price_bound (m k q : ℕ) (labels positions : ℕ→ℕ)
    (labelBound : ∀ i,i<m → labels i<k) (positionBound : ∀ i,i<m → positions i<k) :
    q*((∑ i∈Finset.range m,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*m+111)+3≤
      q*(m+1)*(111+22*Nat.clog 2 (k+1))+3 := by
  have sumBound:=moment_gather_fee_bound m k labels positions labelBound positionBound
  have inner : (∑ i∈Finset.range m,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*m+111≤
      (m+1)*(111+22*Nat.clog 2 (k+1)) := by nlinarith
  calc
    _ ≤ q*((m+1)*(111+22*Nat.clog 2 (k+1)))+3 := Nat.add_le_add_right (Nat.mul_le_mul_left q inner) 3
    _ = _ := by simp only [Nat.mul_assoc]
#print axioms moment_gather_fee_bound
#print axioms all_moment_columns_price_bound
end NLARootBatch.MomentConstruction
end
