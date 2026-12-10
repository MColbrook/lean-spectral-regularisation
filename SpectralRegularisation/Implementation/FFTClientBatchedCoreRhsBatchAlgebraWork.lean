module

/- Attributed source port of BatchedCoreRhsBatchAlgebraWork; original pinned source SHA256 50371190cc33874cd13e7dceb517ffc31b95605991e90d2e8b71fee5c4b8c283. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchDataWork

@[expose] public section

/-! Polynomial views of one executed batch. All views are finite prefixes
of ordinary words; no polynomial or prepared intermediate is a runtime input. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchAlgebra
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedPolynomialWindowRowModel
open NLAFFTClientBatchedPolynomialProductRowModel NLAFFTClientPolynomialTallSkinnyAlgebra

def batchProduct (L : Layout) (start count : ℕ) (initial : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  ∑ inner∈Finset.range L.channels,
    rowPolynomial initial (firstBase L) (twicePrecision L) (row*L.channels+inner)*
      windowPolynomial (gatherLayout L start count) initial inner col

def batchContribution (L : Layout) (start count : ℕ) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  ∑ row∈Finset.range (chunks L), Polynomial.X^(L.shift+row*L.halfPrecision)*
    prefixPolynomial (triplePrecision L) (batchProduct L start count initial row col)

theorem product_from_gather (L : Layout) (start count : ℕ) (initial gathered : ℕ → ℝ)
    (hu : NLABatchedPolynomialWindowData.Completed (gatherLayout L start count) gathered initial
      ((gatherLayout L start count).outRows*(gatherLayout L start count).outCols))
    (hPrefix : ∀ z, z<tileBase L → gathered z=initial z)
    (row col : ℕ) (hr : row<chunks L) (hc : col<count) :
    productPolynomial (productLayout L count) gathered row col=batchProduct L start count initial row col := by
  unfold productPolynomial leftPolynomial rightPolynomial batchProduct
  change (∑ inner∈Finset.range L.channels,
    rowPolynomial gathered (firstBase L) (twicePrecision L) (row*L.channels+inner)*
      rowPolynomial gathered (tileBase L) (twicePrecision L) (inner*count+col))=_
  apply Finset.sum_congr rfl
  intro inner hi
  have hi' : inner<L.channels := Finset.mem_range.mp hi
  have hm:=Nat.mul_le_mul_right L.channels (show row+1 ≤ chunks L by omega)
  have he : row*L.channels+inner<chunks L*L.channels := by nlinarith only [hm,hi']
  have hSpan : firstBase L+2*((chunks L*L.channels)*twicePrecision L) ≤ tileBase L := by
    have h:=first_before_tile L
    dsimp only [firstEnd,twicePrecision] at *
    nlinarith only [h]
  have hLeft:=NLAFFTClientPolynomialArrayViewFrame.row_prefix initial gathered (firstBase L)
    (chunks L*L.channels) (twicePrecision L) (row*L.channels+inner) (tileBase L) hPrefix hSpan he
  have hRight:=gathered_row (gatherLayout L start count) initial gathered inner col hu hi' hc
  change rowPolynomial gathered (tileBase L) (twicePrecision L) (inner*count+col)=_ at hRight
  rw [hLeft,hRight]

theorem second_stored (L : Layout) (start count : ℕ) (initial gathered memory : ℕ → ℝ)
    (hu : NLABatchedPolynomialWindowData.Completed (gatherLayout L start count) gathered initial
      ((gatherLayout L start count).outRows*(gatherLayout L start count).outCols))
    (hPrefix : ∀ z, z<tileBase L → gathered z=initial z)
    (hm : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated (productLayout L count) gathered memory)
    (row col : ℕ) (hr : row<chunks L) (hc : col<count) :
    rowPolynomial memory (secondBase L) (triplePrecision L) (row*count+col)=
      prefixPolynomial (triplePrecision L) (batchProduct L start count initial row col) := by
  have h:=stored_product (productLayout L count) gathered memory hm row col hr hc
  rw [product_from_gather L start count initial gathered hu hPrefix row col hr hc] at h
  exact h

theorem joined_model (L : Layout) (start count : ℕ) (initial memory : ℕ → ℝ)
    (hStored : ∀ row<chunks L,∀ col<count,
      rowPolynomial memory (secondBase L) (triplePrecision L) (row*count+col)=
        prefixPolynomial (triplePrecision L) (batchProduct L start count initial row col))
    (col : ℕ) (hc : col<count) :
    NLAFFTClientBatchedPolynomialJoinAlgebra.joinedPolynomial
      (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start count) memory col=
      batchContribution L start count initial col := by
  unfold NLAFFTClientBatchedPolynomialJoinAlgebra.joinedPolynomial batchContribution
  change (∑ row∈Finset.range (chunks L),Polynomial.X^(L.shift+row*L.halfPrecision)*
    rowPolynomial memory (secondBase L) (triplePrecision L) (row*count+col))=_
  apply Finset.sum_congr rfl
  intro row hr
  rw [hStored row (Finset.mem_range.mp hr) col hc]

end NLAFFTClientBatchedCoreRhsBatchAlgebra
