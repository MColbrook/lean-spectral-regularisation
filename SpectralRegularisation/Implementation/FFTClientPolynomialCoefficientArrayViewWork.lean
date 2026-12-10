module

/- Attributed source port of PolynomialCoefficientArrayViewWork; original pinned source SHA256 5007cc1e8c0ccfdb4ff9e313c18b6821d8c1ab75419a3799d565566e5ff88f6d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientExecutionWork

@[expose] public section

/-! A ghost polynomial view is derived from an ordinary finite prefix of words.
It is neither a runtime polynomial object nor an additional input promise. -/
noncomputable section
namespace NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientPolynomialMatrixCoefficientAlgebra

def rowPolynomial (memory : ℕ → ℝ) (base count entry : ℕ) : Polynomial ℂ :=
  Polynomial.ofFn count (fun i => NLAPolynomialDegree.readComplex memory base (entry*count+i.val))

def matrixPolynomial (memory : ℕ → ℝ) (base order count i j : ℕ) : Polynomial ℂ :=
  rowPolynomial memory base count (i*order+j)

theorem row_degree (memory : ℕ → ℝ) (base count entry : ℕ) :
    (rowPolynomial memory base count entry).degree < (count:WithBot ℕ) :=
  Polynomial.ofFn_degree_lt _

theorem row_coefficient (memory : ℕ → ℝ) (base count entry k : ℕ) (hk : k < count) :
    (rowPolynomial memory base count entry).coeff k=
      NLAPolynomialDegree.readComplex memory base (entry*count+k) :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hk

theorem flat_matrix (memory : ℕ → ℝ) (base order count entry : ℕ) :
    flatPolynomial (matrixPolynomial memory base order count) order entry=
      rowPolynomial memory base count entry := by
  unfold flatPolynomial matrixPolynomial
  rw [Nat.mul_comm (entry/order) order,Nat.div_add_mod]

theorem matrix_degrees (memory : ℕ → ℝ) (base order count : ℕ) :
    ∀ i < order, ∀ j < order,
      (matrixPolynomial memory base order count i j).degree < (count:WithBot ℕ) := by
  intro i _ j _
  exact row_degree memory base count (i*order+j)

theorem matrix_coefficients (memory : ℕ → ℝ) (base order count : ℕ) :
    NLAFFTClientPolynomialArrayEvaluationData.Coefficients memory base (order*order) count
      (flatPolynomial (matrixPolynomial memory base order count) order) := by
  intro entry _ k hk
  rw [flat_matrix,row_coefficient memory base count entry k hk]

end NLAFFTClientPolynomialCoefficientArrayView
