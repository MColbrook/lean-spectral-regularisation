module

/- Attributed source port of BatchedGeneralQPreparationAlgebraWork; original pinned source SHA256 3161bc4607f154fb07dbc178da7346187b71667e2feaab80cdea90d9ea4cb106. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSourceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQPreparationAlgebra
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreHalfSwapCoefficient
open NLAFFTClientBatchedGeneralQPreparationData NLANewtonDivisionAlgebra NLANewtonReciprocal

def preparedPolynomial (n source : ℕ) (Q : ℂ[X]) (initial : ℕ → ℝ) (row : ℕ) : ℂ[X]:=
  truncate (n-1) ((rowPolynomial initial source n row).reflect (n-1)*inverseAt Q.reverse (n-1))

theorem reflected_row_degree (n source row : ℕ) (hn : 0<n) (initial : ℕ → ℝ) :
    ((rowPolynomial initial source n row).reflect (n-1)).degree < (n:WithBot ℕ) := by
  have hd:=row_degree initial source n row
  have hnd : (rowPolynomial initial source n row).natDegree<n := by
    by_cases hz : rowPolynomial initial source n row=0
    · simpa only [hz,Polynomial.natDegree_zero] using hn
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hd
  have hr:=Polynomial.natDegree_reflect_le (N:=n-1) (p:=rowPolynomial initial source n row)
  apply Polynomial.degree_le_natDegree.trans_lt
  exact_mod_cast (show ((rowPolynomial initial source n row).reflect (n-1)).natDegree<n by omega)

theorem reversed_row_eq (n width source base row : ℕ) (hn : 0<n) (hr : row<width)
    (initial memory : ℕ → ℝ)
    (h : NLAFFTClientBatchedRowReverseData.Reversed initial memory source base width n) :
    rowPolynomial memory base n row=(rowPolynomial initial source n row).reflect (n-1) :=
  NLAFFTClientBatchedCoreStoppedSource.row_eq_of_rows memory base width n row _ h hr
    (reflected_row_degree n source row hn initial)

theorem inverse_row_eq (n pad : ℕ) (Q : ℂ[X]) (memory : ℕ → ℝ)
    (h : ∀ i<n,readComplex memory pad i=(inverseAt Q.reverse (n-1)).coeff i) :
    rowPolynomial memory pad n 0=inverseAt Q.reverse (n-1) := by
  have hp : Rows memory pad 1 n (fun _=>inverseAt Q.reverse (n-1)) := by
    intro row hr i hi
    have hz : row=0:=by omega
    simpa only [hz,Nat.zero_mul,Nat.zero_add] using h i hi
  apply NLAFFTClientBatchedCoreStoppedSource.row_eq_of_rows memory pad 1 n 0 _ hp (by decide)
  exact (inverseAt_degree Q.reverse (n-1)).trans_le (by exact_mod_cast (show n-1≤n by omega))

theorem product_coeff (n width source base row k : ℕ) (Q : ℂ[X])
    (initial memory : ℕ → ℝ) (hr : row<width) (hk : k<n-1)
    (hV : NLAFFTClientBatchedRowReverseData.Reversed initial memory source base width n)
    (hInverse : ∀ i<n,readComplex memory (inversePaddedBase n width base) i=
      (inverseAt Q.reverse (n-1)).coeff i) :
    (NLAFFTClientBatchedScalarColumnProductData.productPolynomial (productLayout n width base) memory row).coeff k=
      (preparedPolynomial n source Q initial row).coeff k := by
  have hn : 0<n:=by omega
  have hv:=reversed_row_eq n width source base row hn hr initial memory hV
  have hi:=inverse_row_eq n (inversePaddedBase n width base) Q memory hInverse
  simp only [NLAFFTClientBatchedScalarColumnProductData.productPolynomial,productLayout,Finset.sum_range_one,
    Nat.mul_one,Nat.add_zero,hv,hi,preparedPolynomial,truncate_coeff_below (n-1) _ k hk]

end NLAFFTClientBatchedGeneralQPreparationAlgebra
