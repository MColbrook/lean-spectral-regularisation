module

/- Attributed source port of BatchedPolynomialJoinAlgebraWork; original pinned source SHA256 cb1d5e49fa49fa63a26e8868cadcdc9df04f3bf6e09316441b28885843d0bfbe. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinDataWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialCoefficientArrayViewWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayViewFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinAlgebra
open NLABatchedPolynomialJoinData
open scoped BigOperators

def sourcePolynomial (L : Layout) (memory : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial memory L.source L.inputCount (row*L.cols+col)

def contribution (L : Layout) (memory : ℕ → ℝ) (row col k : ℕ) : ℂ :=
  if offset L row ≤ k ∧ k-offset L row<L.inputCount then
    NLAPolynomialDegree.readComplex memory L.source ((row*L.cols+col)*L.inputCount+(k-offset L row))
  else 0

def accumulated (L : Layout) (memory : ℕ → ℝ) (rows col k : ℕ) : ℂ :=
  ∑ row∈Finset.range rows, contribution L memory row col k

def joinedPolynomial (L : Layout) (memory : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  ∑ row∈Finset.range L.rows, Polynomial.X^(offset L row)*sourcePolynomial L memory row col

theorem accumulated_zero (L : Layout) (memory : ℕ → ℝ) (col k : ℕ) :
    accumulated L memory 0 col k=0 := by simp [accumulated]

theorem accumulated_succ (L : Layout) (memory : ℕ → ℝ) (row col k : ℕ) :
    accumulated L memory (row+1) col k=accumulated L memory row col k+contribution L memory row col k := by
  simp only [accumulated,Finset.sum_range_succ]

theorem contribution_coefficient (L : Layout) (memory : ℕ → ℝ) (row col k : ℕ) :
    (Polynomial.X^(offset L row)*sourcePolynomial L memory row col).coeff k=
      contribution L memory row col k := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hOffset : offset L row ≤ k
  · rw [if_pos hOffset]
    by_cases hCount : k-offset L row<L.inputCount
    · simp only [contribution,if_pos (And.intro hOffset hCount),sourcePolynomial]
      exact NLAFFTClientPolynomialCoefficientArrayView.row_coefficient memory L.source L.inputCount
        (row*L.cols+col) (k-offset L row) hCount
    · have hZero : (sourcePolynomial L memory row col).coeff (k-offset L row)=0 := by
        apply (Polynomial.degree_lt_iff_coeff_zero _ _).mp
          (NLAFFTClientPolynomialCoefficientArrayView.row_degree memory L.source L.inputCount (row*L.cols+col))
        omega
      simpa only [contribution,if_neg (show ¬(offset L row≤k ∧ k-offset L row<L.inputCount) by omega)] using hZero
  · simp only [if_neg hOffset,contribution,if_neg (show ¬(offset L row≤k ∧ k-offset L row<L.inputCount) by omega)]

theorem joined_coefficient (L : Layout) (memory : ℕ → ℝ) (col k : ℕ) :
    (joinedPolynomial L memory col).coeff k=accumulated L memory L.rows col k := by
  simp only [joinedPolynomial,Polynomial.finsetSum_coeff,contribution_coefficient,accumulated]

theorem clipped_active (L : Layout) (row k : ℕ) (hk : k<L.outputCount) :
    (offset L row ≤ k ∧ k-offset L row<L.inputCount) ↔
      (offset L row ≤ k ∧ k-offset L row<addCount L row) := by
  dsimp only [addCount]
  omega

end NLAFFTClientBatchedPolynomialJoinAlgebra

