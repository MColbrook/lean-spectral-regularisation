module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryArgumentsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryCrop
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAUniformGramInverseCropAlgebra

/-- The actual strided row-copy postcondition is exactly the leading square
matrix, for every order including zero. -/
theorem crop_values (n N source output : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ)
    (hWords : ∀ i<n, ∀ j<2*n, after (output+2*i*n+j)=before (source+2*i*N+j)) :
    readRect after output n n=leadingMatrix hN (readRect before source N N) := by
  have h := cropProgram_rectangular_values n N n source output before after hWords
  exact h

theorem cropped_inverse (n N source output a : ℕ) (hN : n ≤ N) (original before after : ℕ → ℝ)
    (hWords : ∀ i<n, ∀ j<2*n, after (output+2*i*n+j)=before (source+2*i*N+j))
    (hInverse : readRect before source N N*
      NLAIdentityPaddingRefinement.paddedIdentity n N hN (readRect original a n n)=1) :
    readRect after output n n*readRect original a n n=1 ∧
      readRect original a n n*readRect after output n n=1 := by
  rw [crop_values n N source output hN before after hWords]
  exact crop_padded_inverse n N hN _ _ hInverse

end NLAStructuredInverseArbitraryCrop
