module

/- Attributed source port of BatchedCoreLeafModelWork; original pinned source SHA256 ce449b0a7c650acefb090872ee0551fabd64fd4243815ae7345f88537b30afac. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstProductModelWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreWeightChunkModelWork

@[expose] public section

/-! The leaf stores the first Gram prefix BEFORE multiplying by U.
Dropping this truncation would compute a different modular core. -/
noncomputable section
namespace NLAFFTClientBatchedCoreLeafModel
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedPolynomialWindowRowModel NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientPolynomialTallSkinnyAlgebra

def leafProduct (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  ∑ a∈Finset.range L.alpha,windowPolynomial (weightLayout L) initial row a*
    prefixPolynomial L.halfPrecision (firstProduct L initial a col)

theorem leafProduct_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (leafProduct L initial row col).degree<(twicePrecision L:WithBot ℕ) := by
  apply sum_degree_lt
  intro a _
  have h:=NLABatchedPolynomialSplit.degree_product_lt_add _ _ L.halfPrecision L.halfPrecision
    (weight_degree L initial row a) (prefix_degree L.halfPrecision (firstProduct L initial a col))
  simpa only [twicePrecision,two_mul] using h

theorem first_stored_leaf (L : Layout) (original gathered memory : ℕ → ℝ) (hMode : L.mode≠0)
    (hw : NLABatchedPolynomialWindowData.Completed (weightLayout L) gathered original
      ((weightLayout L).outRows*(weightLayout L).outCols))
    (hv : NLABatchedPolynomialWindowData.Completed (leftLayout L) gathered original
      ((leftLayout L).outRows*(leftLayout L).outCols))
    (hright : NLABatchedPolynomialWindowData.Completed (rightLayout L) gathered original
      ((rightLayout L).outRows*(rightLayout L).outCols))
    (hm : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated (firstLayout L) gathered memory)
    (a col : ℕ) (ha : a<L.alpha) (hc : col<L.beta) :
    rowPolynomial memory (firstBase L) L.halfPrecision (a*L.beta+col)=
      prefixPolynomial L.halfPrecision (firstProduct L original a col) := by
  have ha' : a<(firstLayout L).rows := by simpa only [firstLayout,firstRows,if_neg hMode] using ha
  have hc' : col<(firstLayout L).cols := by simpa only [firstLayout,firstCols,if_neg hMode] using hc
  simpa only [firstKeep,firstCols,if_neg hMode] using
    first_stored L original gathered memory hw hv hright hm a col ha' hc'

theorem leaf_product_from_first (L : Layout) (original memory : ℕ → ℝ) (hMode : L.mode≠0)
    (hWeight : NLABatchedPolynomialWindowData.Completed (weightLayout L) memory original
      ((weightLayout L).outRows*(weightLayout L).outCols))
    (hFirst : ∀ a<L.alpha,∀ col<L.beta,rowPolynomial memory (firstBase L) L.halfPrecision (a*L.beta+col)=
      prefixPolynomial L.halfPrecision (firstProduct L original a col))
    (row col : ℕ) (hr : row<chunks L) (hc : col<L.beta) :
    productPolynomial (secondLayout L) memory row col=leafProduct L original row col := by
  simp only [productPolynomial,leftPolynomial,rightPolynomial,secondLayout,secondInner,secondCount,
    secondLeft,secondRight,if_neg hMode,leafProduct]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a<L.alpha := Finset.mem_range.mp ha
  have hW:=gathered_row (weightLayout L) original memory row a hWeight hr ha'
  change rowPolynomial memory (weightBase L) L.halfPrecision (row*L.alpha+a)=_ at hW
  rw [hW,hFirst a ha' col hc]

theorem second_stored_leaf (L : Layout) (original initial memory : ℕ → ℝ) (hMode : L.mode≠0)
    (hWeight : NLABatchedPolynomialWindowData.Completed (weightLayout L) initial original
      ((weightLayout L).outRows*(weightLayout L).outCols))
    (hFirst : ∀ a<L.alpha,∀ col<L.beta,rowPolynomial initial (firstBase L) L.halfPrecision (a*L.beta+col)=
      prefixPolynomial L.halfPrecision (firstProduct L original a col))
    (hm : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated (secondLayout L) initial memory)
    (row col : ℕ) (hr : row<chunks L) (hc : col<L.beta) :
    rowPolynomial memory (secondBase L) (twicePrecision L) (row*L.beta+col)=leafProduct L original row col := by
  have h:=stored_product (secondLayout L) initial memory hm row col hr hc
  rw [leaf_product_from_first L original initial hMode hWeight hFirst row col hr hc] at h
  have hd:=prefix_eq_of_degree_lt (twicePrecision L) (leafProduct L original row col)
    (leafProduct_degree L original row col)
  simpa only [secondLayout,secondKeep,if_neg hMode,hd] using h

end NLAFFTClientBatchedCoreLeafModel
