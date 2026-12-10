module

/- Attributed higher-client port of ReferenceCauchyPencilLeftActionAlgebraWork; original
guarded source SHA256 72d6c59b57484063b9184b3f8db20a440d8152a020b69a8870520ed93dcf27bc.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilLeftActionAlgebra
open scoped BigOperators
variable {F : Type*} [Field F]

def leftAction (n k row i : ℕ) (K L : ℕ→F) : F :=
  ∑ a ∈ Finset.range k,K (row*k+a)*L (a*n+i)

def entry (n k row column : ℕ) (lambda L R : ℕ→F) (z : F) : F :=
  NLAScalarCauchyNumeratorAlgebra.cauchySum n lambda
    (fun i=>L (row*n+i)) (fun i=>R (i*k+column)) z

theorem cauchy_left_action (n k row column : ℕ) (lambda K L R : ℕ→F) (z : F) :
    NLAScalarCauchyNumeratorAlgebra.cauchySum n lambda
      (fun i=>leftAction n k row i K L) (fun i=>R (i*k+column)) z=
      ∑ a ∈ Finset.range k,K (row*k+a)*entry n k a column lambda L R z := by
  unfold entry NLAScalarCauchyNumeratorAlgebra.cauchySum leftAction
  simp_rw [Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mul_div_assoc,mul_assoc]

theorem identity_minus_left_action (n k row column : ℕ) (lambda K L R : ℕ→F) (z : F) :
    (if row=column then 1 else 0)-
      NLAScalarCauchyNumeratorAlgebra.cauchySum n lambda
        (fun i=>leftAction n k row i K L) (fun i=>R (i*k+column)) z=
      (if row=column then 1 else 0)-
        ∑ a ∈ Finset.range k,K (row*k+a)*entry n k a column lambda L R z := by
  rw [cauchy_left_action]

end NLAFFTClientReferenceCauchyPencilLeftActionAlgebra
