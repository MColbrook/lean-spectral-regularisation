module

/- Attributed source port of BatchedCoreLeafAlgebraWork; original pinned source SHA256 9c053add4a306aaef3af9d2afd390eb3b9a7939a6debdabb6f9cd7b02473b7cd. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafModelWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLowerCanonicalAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafAlgebra
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafModel
open NLAFFTClientBatchedCoreFirstProductModel NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedPolynomialWindowRowModel NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientPolynomialCoefficientArrayView

def leafContribution (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  ∑ row∈Finset.range (chunks L),Polynomial.X^(L.shift+row*L.halfPrecision)*leafProduct L initial row col

def canonicalLeaf (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  Polynomial.X^L.shift*(∑ a∈Finset.range L.alpha,originalWeight L initial a*
    prefixPolynomial L.halfPrecision (firstProduct L initial a col))

theorem joined_leaf_model (L : Layout) (initial memory : ℕ → ℝ) (hMode : L.mode≠0)
    (hStored : ∀ row<chunks L,∀ col<L.beta,
      rowPolynomial memory (secondBase L) (twicePrecision L) (row*L.beta+col)=leafProduct L initial row col)
    (col : ℕ) (hc : col<L.beta) :
    NLAFFTClientBatchedPolynomialJoinAlgebra.joinedPolynomial (joinLayout L) memory col=leafContribution L initial col := by
  simp only [NLAFFTClientBatchedPolynomialJoinAlgebra.joinedPolynomial,NLAFFTClientBatchedPolynomialJoinAlgebra.sourcePolynomial,
    NLABatchedPolynomialJoinData.offset,joinLayout,secondKeep,if_neg hMode,leafContribution]
  apply Finset.sum_congr rfl
  intro row hr
  rw [hStored row (Finset.mem_range.mp hr) col hc]

theorem leafContribution_eq_canonicalLeaf (L : Layout) (initial : ℕ → ℝ)
    (hPrecision : 0<L.halfPrecision) (col : ℕ) :
    leafContribution L initial col=canonicalLeaf L initial col := by
  unfold leafContribution leafProduct canonicalLeaf
  calc
    _ = Polynomial.X^L.shift*(∑ a∈Finset.range L.alpha,
        (∑ row∈Finset.range (chunks L),Polynomial.X^(row*L.halfPrecision)*
          windowPolynomial (weightLayout L) initial row a)*
            prefixPolynomial L.halfPrecision (firstProduct L initial a col)) := by
      simp only [pow_add,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      apply congrArg (fun p : Polynomial ℂ => Polynomial.X^L.shift*p)
      apply Finset.sum_congr rfl
      intro a ha
      rw [NLAFFTClientBatchedCoreLowerCanonicalAlgebra.weight_join_range L initial hPrecision a (Finset.mem_range.mp ha)]

end NLAFFTClientBatchedCoreLeafAlgebra
