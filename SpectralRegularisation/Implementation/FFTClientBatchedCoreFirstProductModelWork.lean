module

/- Attributed source port of BatchedCoreFirstProductModelWork; original pinned source SHA256 2fc8c5fa542340f70d53aa94dcc4c28137c9eb2866b92ff40ae5299dc6fbb49d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductGathersWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialWindowRowModelWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialProductRowModelWork
public import SpectralRegularisation.Implementation.BatchedPolynomialSplitWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedPolynomialWindowRowModel NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientPolynomialTallSkinnyAlgebra

/-- Pure model derived from original words; no polynomial is a runtime input. -/
def firstProduct (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  if L.mode=0 then
    ∑ inner∈Finset.range L.alpha,
      windowPolynomial (weightLayout L) initial row inner*windowPolynomial (leftLayout L) initial inner col
  else
    ∑ inner∈Finset.range L.channels,
      windowPolynomial (leftLayout L) initial row inner*windowPolynomial (rightLayout L) initial inner col

theorem sum_degree_lt (N count : ℕ) (f : ℕ → Polynomial ℂ)
    (hf : ∀ i<count,(f i).degree<(N:WithBot ℕ)) :
    (∑ i∈Finset.range count,f i).degree<(N:WithBot ℕ) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (ih (fun i hi => hf i (by omega))) (hf count (by omega)))

theorem weight_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (windowPolynomial (weightLayout L) initial row col).degree<(L.halfPrecision:WithBot ℕ) :=
  window_degree (weightLayout L) initial row col

theorem left_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (windowPolynomial (leftLayout L) initial row col).degree<(L.halfPrecision:WithBot ℕ) :=
  window_degree (leftLayout L) initial row col

theorem right_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (windowPolynomial (rightLayout L) initial row col).degree<(L.halfPrecision:WithBot ℕ) :=
  padded_window_degree (rightLayout L) initial row col rfl (right_count_bounds L).1

theorem first_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (firstProduct L initial row col).degree<(twicePrecision L:WithBot ℕ) := by
  unfold firstProduct
  split
  · apply sum_degree_lt
    intro inner hi
    simpa only [twicePrecision,two_mul] using
      NLABatchedPolynomialSplit.degree_product_lt_add _ _ L.halfPrecision L.halfPrecision
        (weight_degree L initial row inner) (left_degree L initial inner col)
  · apply sum_degree_lt
    intro inner hi
    simpa only [twicePrecision,two_mul] using
      NLABatchedPolynomialSplit.degree_product_lt_add _ _ L.halfPrecision L.halfPrecision
        (left_degree L initial row inner) (right_degree L initial inner col)

theorem first_product_from_gathers (L : Layout) (initial memory : ℕ → ℝ)
    (hw : NLABatchedPolynomialWindowData.Completed (weightLayout L) memory initial ((weightLayout L).outRows*(weightLayout L).outCols))
    (hv : NLABatchedPolynomialWindowData.Completed (leftLayout L) memory initial ((leftLayout L).outRows*(leftLayout L).outCols))
    (hright : NLABatchedPolynomialWindowData.Completed (rightLayout L) memory initial ((rightLayout L).outRows*(rightLayout L).outCols))
    (row col : ℕ) (hr : row<(firstLayout L).rows) (hc : col<(firstLayout L).cols) :
    productPolynomial (firstLayout L) memory row col=firstProduct L initial row col := by
  by_cases hm : L.mode=0
  · have hrow : row<chunks L := by simpa [firstLayout,firstRows,hm] using hr
    have hcol : col<L.channels := by simpa [firstLayout,firstCols,hm] using hc
    simp only [firstProduct,if_pos hm,productPolynomial,leftPolynomial,rightPolynomial,
      firstLayout,firstRows,firstInner,firstCols,firstLeft,firstRight,if_pos hm]
    change (∑ inner∈Finset.range L.alpha,
      rowPolynomial memory (weightBase L) L.halfPrecision (row*L.alpha+inner)*
      rowPolynomial memory (leftBase L) L.halfPrecision (inner*L.channels+col))=_
    apply Finset.sum_congr rfl
    intro inner hi
    have hi':inner<L.alpha:=Finset.mem_range.mp hi
    have hW : rowPolynomial memory (weightBase L) L.halfPrecision (row*L.alpha+inner)=
        windowPolynomial (weightLayout L) initial row inner := by
      simpa only [weightLayout] using gathered_row (weightLayout L) initial memory row inner hw hrow hi'
    have hV : rowPolynomial memory (leftBase L) L.halfPrecision (inner*L.channels+col)=
        windowPolynomial (leftLayout L) initial inner col := by
      simpa only [leftLayout] using gathered_row (leftLayout L) initial memory inner col hv hi' hcol
    rw [hW,hV]
  · have hrow : row<L.alpha := by simpa [firstLayout,firstRows,hm] using hr
    have hcol : col<L.beta := by simpa [firstLayout,firstCols,hm] using hc
    simp only [firstProduct,if_neg hm,productPolynomial,leftPolynomial,rightPolynomial,
      firstLayout,firstRows,firstInner,firstCols,firstLeft,firstRight,if_neg hm]
    change (∑ inner∈Finset.range L.channels,
      rowPolynomial memory (leftBase L) L.halfPrecision (row*L.channels+inner)*
      rowPolynomial memory (rightBase L) L.halfPrecision (inner*L.beta+col))=_
    apply Finset.sum_congr rfl
    intro inner hi
    have hi':inner<L.channels:=Finset.mem_range.mp hi
    have hvw:=gathered_row (leftLayout L) initial memory row inner hv hrow hi'
    have hrw:=gathered_row (rightLayout L) initial memory inner col hright hi' hcol
    have hrw' : rowPolynomial memory (rightBase L) L.halfPrecision (inner*L.beta+col)=
        windowPolynomial (rightLayout L) initial inner col := by
      simpa only [rightLayout,rightCount,if_neg hm] using hrw
    have hvw' : rowPolynomial memory (leftBase L) L.halfPrecision (row*L.channels+inner)=
        windowPolynomial (leftLayout L) initial row inner := by
      simpa only [leftLayout] using hvw
    rw [hvw',hrw']

theorem first_stored (L : Layout) (initial gathered memory : ℕ → ℝ)
    (hw : NLABatchedPolynomialWindowData.Completed (weightLayout L) gathered initial ((weightLayout L).outRows*(weightLayout L).outCols))
    (hv : NLABatchedPolynomialWindowData.Completed (leftLayout L) gathered initial ((leftLayout L).outRows*(leftLayout L).outCols))
    (hright : NLABatchedPolynomialWindowData.Completed (rightLayout L) gathered initial ((rightLayout L).outRows*(rightLayout L).outCols))
    (hu : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated (firstLayout L) gathered memory)
    (row col : ℕ) (hr : row<(firstLayout L).rows) (hc : col<(firstLayout L).cols) :
    rowPolynomial memory (firstBase L) (firstKeep L) (row*firstCols L+col)=
      prefixPolynomial (firstKeep L) (firstProduct L initial row col) := by
  have hs:=stored_product (firstLayout L) gathered memory hu row col hr hc
  rw [first_product_from_gathers L initial gathered hw hv hright row col hr hc] at hs
  simpa only [firstLayout] using hs

end NLAFFTClientBatchedCoreFirstProductModel
