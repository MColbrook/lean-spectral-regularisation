module

/- Attributed source port of PolynomialMatrixCoefficientRawExecutionWork; original pinned source SHA256 7f767bffcada7bdf5d5f0e96a618e6e0a70fcb0d7327b17c6cb5d9c4a1592d49. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialCoefficientArrayViewWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientRawExecution
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialMatrixCoefficientProgram NLAFFTClientPolynomialMatrixCoefficientData
open NLAFFTClientPolynomialMatrixCoefficientAlgebra NLAFFTClientPolynomialMatrixCoefficientFrame
open NLAFFTClientPolynomialMatrixCoefficientExecution NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

/-- The executed coefficient product consumes arbitrary ordinary word arrays.
The finite polynomial views and their degree bounds are derived here. -/
theorem rawCoefficientProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (k N a b B : ℕ)
    (hBeforeA : a+2*(k*k)*N ≤ B) (hBeforeC : b+2*(k*k)*N ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hk : s.indices 0=k) (hN : s.indices 1=N)
    (ha : s.indices 15=a) (hb : s.indices 16=b) (hB : s.indices 17=B) :
    ∃ ticks t, execute (coefficientProgram K scheme) ticks s=some t ∧ Halted (coefficientProgram K scheme) t ∧
      ticks ≤ coefficientClock K q R k N ∧
      t.indices 0=k ∧ t.indices 1=samples N ∧ t.indices 16=coefficientBase B k N ∧
      NLAFFTClientPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase B k N)
        (k*k) (samples N)
        (flatPolynomial (productPolynomial (matrixPolynomial s.memory a k N)
          (matrixPolynomial s.memory b k N) k) k) ∧
      Frame B (endAddress K q R B k N) t.memory s.memory ∧
      (∀ i, 10080 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact coefficientProgram_correct K scheme hK hq k N a b B
    (matrixPolynomial s.memory a k N) (matrixPolynomial s.memory b k N)
    (matrix_degrees s.memory a k N) (matrix_degrees s.memory b k N)
    hBeforeA hBeforeC s hpc hk hN ha hb hB
    (matrix_coefficients s.memory a k N) (matrix_coefficients s.memory b k N)

end NLAFFTClientPolynomialMatrixCoefficientRawExecution
