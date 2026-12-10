module

public import SpectralRegularisation.Implementation.RootAssemblyMomentFullPairBlockWork
public import SpectralRegularisation.Implementation.RootBatchMomentScanPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
theorem moment_whole_block_price_bound (m k q : ℕ) (labels positions : ℕ→ℕ)
    (labelBound : ∀ i,i<m → labels i<k) (positionBound : ∀ i,i<m → positions i<k) :
    q*(momentBlockFee m q labels positions+2)+3≤
      (q*q)*(m+1)*(111+22*Nat.clog 2 (k+1))+8*q+3 := by
  have inner:=all_moment_columns_price_bound m k q labels positions labelBound positionBound
  have reduced : q*((∑ i∈Finset.range m,
      (65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*m+111)≤
      q*(m+1)*(111+22*Nat.clog 2 (k+1)) := by omega
  have scaled:=Nat.mul_le_mul_left q reduced
  unfold momentBlockFee
  nlinarith
#print axioms moment_whole_block_price_bound
end NLARootBatch.MomentConstruction
end
