module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventStoredSourceInteractionWork; original source SHA256
d8eaa9cd4a38fffb72cfbea4b48c9e00fa62d27e09ab00a4a0e06bde03883d7a. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventStoredSourceDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventStoredSourceInteraction
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientResolventQueryProductAlgebra
open scoped BigOperators

theorem interactionValue_eq {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) (z : ℂ)
    (i : Fin s) (j : Fin r) :
    interactionValue n r lambda SH Q i.val j.val z memory=
      NLAResolventVectorAlgebra.interaction D.eigenvals z D.Q D.S i j := by
  unfold interactionValue NLAScalarCauchyNumeratorAlgebra.cauchySum
  rw [Finset.sum_range]
  unfold NLAResolventVectorAlgebra.interaction NLAResolventVectorAlgebra.resolvent
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eigenvalue_word D lambda Q F SH memory h a,SH_word D lambda Q F SH memory h i a,
    Q_word D lambda Q F SH memory h a j]
  simp only [div_eq_mul_inv]
  ring

end NLAFFTClientResolventStoredSourceInteraction
