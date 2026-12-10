module

/- Attributed source port of BatchedCoreLowerCanonicalAlgebraWork; original pinned source SHA256 a1307c271fb9456b1c793f1f459075c47f2dabab23ac126a83348749c57c7db9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchOriginalModelWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreWeightChunkModelWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLowerCanonicalAlgebra
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedCoreRhsBatchOriginalModel NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedPolynomialWindowRowModel NLAFFTClientBatchedPolynomialProductRowModel

def lowerProduct (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  ∑ inner∈Finset.range L.channels,firstProduct L initial row inner*
    windowPolynomial (rightLayout L) initial inner col

theorem lowerProduct_degree (L : Layout) (initial : ℕ → ℝ) (row col : ℕ) :
    (lowerProduct L initial row col).degree<(triplePrecision L:WithBot ℕ) := by
  apply sum_degree_lt
  intro inner _
  have h:=NLABatchedPolynomialSplit.degree_product_lt_add _ _ (twicePrecision L) L.halfPrecision
    (first_degree L initial row inner) (right_degree L initial inner col)
  convert h using 1 <;> simp only [twicePrecision,triplePrecision] <;> congr 1 <;> omega

theorem originalContribution_untruncated (L : Layout) (initial : ℕ → ℝ) (col : ℕ) :
    originalContribution L initial col=
      ∑ row∈Finset.range (chunks L),Polynomial.X^(L.shift+row*L.halfPrecision)*lowerProduct L initial row col := by
  unfold originalContribution
  apply Finset.sum_congr rfl
  intro row _
  change Polynomial.X^(_)*prefixPolynomial (triplePrecision L) (lowerProduct L initial row col)=_
  rw [prefix_eq_of_degree_lt _ _ (lowerProduct_degree L initial row col)]

theorem weight_join_range (L : Layout) (initial : ℕ → ℝ) (hPrecision : 0<L.halfPrecision)
    (col : ℕ) (hc : col<L.alpha) :
    (∑ row∈Finset.range (chunks L),Polynomial.X^(row*L.halfPrecision)*
      windowPolynomial (weightLayout L) initial row col)=originalWeight L initial col := by
  have h:=congrFun (joined_weight_chunks L initial hPrecision) ⟨col,hc⟩
  have hSum:=Fin.sum_univ_eq_sum_range (fun row => Polynomial.X^(L.halfPrecision*row)*
    windowPolynomial (weightLayout L) initial row col) (chunks L)
  calc
    _ = ∑ row : Fin (chunks L),Polynomial.X^(L.halfPrecision*row.val)*
        windowPolynomial (weightLayout L) initial row.val col := by
      simpa only [Nat.mul_comm] using hSum.symm
    _ = _ := by simpa only [NLABatchedPolynomialReshape.joinRows] using h

theorem distribute_lower (rows alpha channels shift h : ℕ)
    (U V : ℕ → ℕ → Polynomial ℂ) (W : ℕ → Polynomial ℂ) :
    (∑ row∈Finset.range rows,Polynomial.X^(shift+row*h)*
      (∑ inner∈Finset.range channels,(∑ a∈Finset.range alpha,U row a*V a inner)*W inner))=
    Polynomial.X^shift*(∑ a∈Finset.range alpha,
      (∑ row∈Finset.range rows,Polynomial.X^(row*h)*U row a)*
        (∑ inner∈Finset.range channels,V a inner*W inner)) := by
  simp only [pow_add,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  conv_lhs =>
    arg 2
    ext row
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

def canonicalLower (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  Polynomial.X^L.shift*(∑ a∈Finset.range L.alpha,originalWeight L initial a*
    (∑ inner∈Finset.range L.channels,
      windowPolynomial (leftLayout L) initial a inner*windowPolynomial (rightLayout L) initial inner col))

theorem originalContribution_eq_canonicalLower (L : Layout) (initial : ℕ → ℝ)
    (hMode : L.mode=0) (hPrecision : 0<L.halfPrecision) (col : ℕ) :
    originalContribution L initial col=canonicalLower L initial col := by
  rw [originalContribution_untruncated]
  simp only [lowerProduct,firstProduct,if_pos hMode]
  rw [distribute_lower]
  unfold canonicalLower
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [weight_join_range L initial hPrecision a (Finset.mem_range.mp ha)]

end NLAFFTClientBatchedCoreLowerCanonicalAlgebra
