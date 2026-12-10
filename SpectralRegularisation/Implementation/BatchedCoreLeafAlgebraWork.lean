module

public import SpectralRegularisation.Implementation.BatchedCoreLeafModelWork
public import SpectralRegularisation.Implementation.BatchedCoreLowerCanonicalAlgebraWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreLeafAlgebra
open NLABatchedCoreTwoProductData NLABatchedCoreLeafModel
open NLABatchedCoreFirstProductModel NLABatchedCoreWeightChunkModel
open NLABatchedPolynomialWindowRowModel NLABatchedPolynomialProductRowModel
open NLAPolynomialCoefficientArrayView

def leafContribution (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  ∑ row∈Finset.range (chunks L),Polynomial.X^(L.shift+row*L.halfPrecision)*leafProduct L initial row col

def canonicalLeaf (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  Polynomial.X^L.shift*(∑ a∈Finset.range L.alpha,originalWeight L initial a*
    prefixPolynomial L.halfPrecision (firstProduct L initial a col))

theorem joined_leaf_model (L : Layout) (initial memory : ℕ → ℝ) (hMode : L.mode≠0)
    (hStored : ∀ row<chunks L,∀ col<L.beta,
      rowPolynomial memory (secondBase L) (twicePrecision L) (row*L.beta+col)=leafProduct L initial row col)
    (col : ℕ) (hc : col<L.beta) :
    NLABatchedPolynomialJoinAlgebra.joinedPolynomial (joinLayout L) memory col=leafContribution L initial col := by
  simp only [NLABatchedPolynomialJoinAlgebra.joinedPolynomial,NLABatchedPolynomialJoinAlgebra.sourcePolynomial,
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
      rw [NLABatchedCoreLowerCanonicalAlgebra.weight_join_range L initial hPrecision a (Finset.mem_range.mp ha)]

end NLABatchedCoreLeafAlgebra
