module

/- Attributed source port of BatchedCoreTwoProductGeometryWork; original pinned source SHA256 d0d27e7aacc0bf5ad653dd794b2f05c1963776e0e67a52a62f20c4e964ebd92c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductGeometry
open NLAFFTClientBatchedCoreTwoProductData

theorem buffer_order (L : Layout) :
    L.buffer ≤ weightBase L ∧ weightBase L ≤ leftBase L ∧ leftBase L ≤ rightBase L ∧
    rightBase L ≤ firstBase L ∧ firstBase L ≤ secondBase L ∧ secondBase L ≤ bufferEnd L := by
  simp only [weightBase,leftBase,rightBase,firstBase,secondBase,bufferEnd]
  omega

theorem first_sources_before (L : Layout) :
    (firstLayout L).left+2*((firstLayout L).rows*(firstLayout L).inner*(firstLayout L).inputCount) ≤ (firstLayout L).output ∧
    (firstLayout L).right+2*((firstLayout L).inner*(firstLayout L).cols*(firstLayout L).inputCount) ≤ (firstLayout L).output := by
  by_cases hm : L.mode=0 <;> constructor <;>
    simp [firstLayout,firstRows,firstCols,firstInner,firstKeep,firstLeft,firstRight,
      weightBase,leftBase,rightBase,firstBase,twicePrecision,hm] <;> nlinarith only [Nat.zero_le (chunks L*L.alpha*L.halfPrecision),Nat.zero_le (L.alpha*L.channels*L.halfPrecision),Nat.zero_le (L.channels*L.beta*L.halfPrecision),Nat.zero_le (chunks L*L.channels*L.halfPrecision),Nat.zero_le (L.alpha*L.beta*L.halfPrecision)]

theorem second_sources_before (L : Layout) :
    (secondLayout L).left+2*((secondLayout L).rows*(secondLayout L).inner*(secondLayout L).inputCount) ≤ (secondLayout L).output ∧
    (secondLayout L).right+2*((secondLayout L).inner*(secondLayout L).cols*(secondLayout L).inputCount) ≤ (secondLayout L).output := by
  by_cases hm : L.mode=0 <;> constructor <;>
    simp [secondLayout,secondInner,secondCount,secondLeft,secondRight,
      weightBase,leftBase,rightBase,firstBase,secondBase,twicePrecision,hm] <;> nlinarith only [Nat.zero_le (chunks L*L.alpha*L.halfPrecision),Nat.zero_le (L.alpha*L.channels*L.halfPrecision),Nat.zero_le (L.channels*L.beta*L.halfPrecision),Nat.zero_le (chunks L*L.channels*L.halfPrecision),Nat.zero_le (L.alpha*L.beta*L.halfPrecision)]

theorem output_capacities (L : Layout) :
    (firstLayout L).output+2*((firstLayout L).rows*(firstLayout L).cols*(firstLayout L).keep) ≤ secondBase L ∧
    (secondLayout L).output+2*((secondLayout L).rows*(secondLayout L).cols*(secondLayout L).keep) ≤ bufferEnd L := by
  have h1:=first_capacity L
  have h2:=second_capacity L
  dsimp only [firstLayout,secondLayout,secondBase,bufferEnd]
  constructor <;> nlinarith

theorem truncation_bounds (L : Layout) :
    (firstLayout L).keep ≤ 2*(firstLayout L).inputCount+1 ∧
    (secondLayout L).keep ≤ 2*(secondLayout L).inputCount+1 := by
  by_cases hm : L.mode=0 <;>
    simp [firstLayout,firstKeep,secondLayout,secondCount,secondKeep,twicePrecision,triplePrecision,hm] <;> omega

theorem column_bounds (L : Layout) (hg : L.channels ≤ L.order) (hb : L.beta ≤ L.order) :
    (firstLayout L).cols ≤ L.order ∧ (secondLayout L).cols ≤ L.order := by
  by_cases hm : L.mode=0 <;> simp [firstLayout,firstCols,secondLayout,hm,hg,hb]

theorem window_shift_bounds (L : Layout) :
    (weightLayout L).shift+(weightLayout L).sourceCount ≤ (weightLayout L).outCount ∧
    (leftLayout L).shift+(leftLayout L).sourceCount ≤ (leftLayout L).outCount ∧
    (rightLayout L).shift+(rightLayout L).sourceCount ≤ (rightLayout L).outCount := by
  simpa [weightLayout,leftLayout,rightLayout] using (right_count_bounds L).1

end NLAFFTClientBatchedCoreTwoProductGeometry
