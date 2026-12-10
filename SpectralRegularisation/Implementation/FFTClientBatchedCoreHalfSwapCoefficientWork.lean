module

/- Attributed source port of BatchedCoreHalfSwapCoefficientWork; original pinned source SHA256 ffc4bc20f995c79ae8cf7927f2ddb9ee7a38da835e3f95dc21eb58c1787ed61f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapExecutionWork
public import SpectralRegularisation.Implementation.BatchedModularCoreWork
public import SpectralRegularisation.Implementation.NewtonReciprocalWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapCoefficient
open Polynomial DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreHalfSwapData NLAFFTClientBatchedCoreHalfSwapExecution
open NLABatchedPolynomialSplit

def Rows (memory : ℕ → ℝ) (base E N : ℕ) (p : ℕ → ℂ[X]) : Prop :=
  ∀ row<E, ∀ i<N, NLAPolynomialDegree.readComplex memory base (row*N+i)=(p row).coeff i

theorem low_coeff (h i : ℕ) (p : ℂ[X]) (hi : i<h) :
    (low h p).coeff i=p.coeff i :=
  NLANewtonReciprocal.truncate_coeff_below h p i hi

theorem high_coeff (h i : ℕ) (p : ℂ[X]) : (high h p).coeff i=p.coeff (h+i) := by
  have he := congrArg (fun q : ℂ[X] => q.coeff (i+h)) (split_decomposition h p)
  have hz : (low h p).coeff (i+h)=0 := NLANewtonReciprocal.truncate_coeff_above h p (i+h) (by omega)
  rw [coeff_add,hz,zero_add,coeff_X_pow_mul] at he
  simpa only [Nat.add_comm] using he.symm

theorem swapped_coefficients (before after : ℕ → ℝ) (source output E h : ℕ)
    (p : ℕ → ℂ[X]) (hp : Rows before source E (2*h) p)
    (hs : Swapped after before source output E h) :
    ∀ row<E, ∀ i<h,
      NLAPolynomialDegree.readComplex after output ((2*row)*h+i)=(high h (p row)).coeff i ∧
      NLAPolynomialDegree.readComplex after output ((2*row+1)*h+i)=(low h (p row)).coeff i := by
  intro row hr i hi
  have h0 := (hs row hr (2*i) (by omega)).1
  have h1 := (hs row hr (2*i+1) (by omega)).1
  have l0 := (hs row hr (2*i) (by omega)).2
  have l1 := (hs row hr (2*i+1) (by omega)).2
  have hHigh := hp row hr (h+i) (by omega)
  have hLow := hp row hr i (by omega)
  rw [high_coeff,low_coeff h i (p row) hi,←hHigh,←hLow]
  have p0 : output+2*((2*row)*h+i)=output+4*h*row+2*i := by ring
  have p1 : output+2*((2*row+1)*h+i)=output+4*h*row+2*h+2*i := by ring
  have q0 : source+2*(row*(2*h)+(h+i))=source+4*h*row+2*h+2*i := by ring
  have q1 : source+2*(row*(2*h)+i)=source+4*h*row+2*i := by ring
  constructor <;> apply Complex.ext <;>
    simp only [NLAPolynomialDegree.readComplex,p0,p1,q0,q1]
  · exact h0
  · simpa only [Nat.add_assoc] using h1
  · exact l0
  · simpa only [Nat.add_assoc] using l1

theorem unchanged_coefficients (memory : ℕ → ℝ) (base E h : ℕ)
    (p : ℕ → ℂ[X]) (hp : Rows memory base E (2*h) p) :
    ∀ row<E, ∀ i<h,
      NLAPolynomialDegree.readComplex memory base ((2*row)*h+i)=(low h (p row)).coeff i ∧
      NLAPolynomialDegree.readComplex memory base ((2*row+1)*h+i)=(high h (p row)).coeff i := by
  intro row hr i hi
  rw [high_coeff,low_coeff h i (p row) hi]
  constructor
  · simpa only [show (2*row)*h+i=row*(2*h)+i by ring] using hp row hr i (by omega)
  · simpa only [show (2*row+1)*h+i=row*(2*h)+(h+i) by ring] using hp row hr (h+i) (by omega)

end NLAFFTClientBatchedCoreHalfSwapCoefficient
