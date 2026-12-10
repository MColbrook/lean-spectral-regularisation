module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventStoredSourceSmallWork; original source SHA256
2a99f769356ffe458836ad113fb50b3d75bbe4b38e492d6d2d32b8f6d74afe7b. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventStoredSourceInteractionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventStoredSourceSmall
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientResolventStoredSourceInteraction
open NLAFFTClientResolventQueryProductAlgebra NLAFFTClientResolventQueryCofactorMeaning
open scoped BigOperators

theorem delta_eq_one {k : ℕ} (i j : Fin k) :
    (if i.val=j.val then (1 : ℂ) else 0)=(1 : Matrix (Fin k) (Fin k) ℂ) i j := by
  classical
  by_cases he : i=j
  · subst j
    simp
  · have hv : i.val≠j.val := fun hh=>he (Fin.ext hh)
    simp [Matrix.one_apply,he,hv]

theorem rightSmall_eq {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH queries node : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) :
    smallMatrix true n r s queries lambda F SH Q node memory=
      NLAResolventVectorAlgebra.rightSmall D.eigenvals (readComplex memory queries node) D.Q D.F D.S := by
  apply Matrix.ext
  intro i j
  change (if i.val=j.val then (1 : ℂ) else 0)-pencilValue true n r s queries lambda F SH Q i.val j.val node memory=_
  rw [delta_eq_one,NLAResolventVectorAlgebra.rightSmall,Matrix.sub_apply]
  congr 1
  simp only [pencilValue,Bool.false_eq_true,↓reduceIte]
  rw [Finset.sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [F_word D lambda Q F SH memory h i a,
    interactionValue_eq D lambda Q F SH memory h (readComplex memory queries node) a j]

theorem leftSmall_eq {n r s : ℕ} (D : SourceData n r s) (lambda Q F SH queries node : ℕ)
    (memory : ℕ→ℝ) (h : SourceWords D lambda Q F SH memory) :
    smallMatrix false n s r queries lambda Q F SH node memory=
      NLAResolventVectorAlgebra.leftSmall D.eigenvals (readComplex memory queries node) D.Q D.F D.S := by
  apply Matrix.ext
  intro i j
  change (if i.val=j.val then (1 : ℂ) else 0)-pencilValue false n s r queries lambda Q F SH i.val j.val node memory=_
  rw [delta_eq_one,NLAResolventVectorAlgebra.leftSmall,Matrix.sub_apply]
  congr 1
  simp only [pencilValue,Bool.false_eq_true,↓reduceIte]
  rw [Finset.sum_range,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [interactionValue_eq D lambda Q F SH memory h (readComplex memory queries node) i a,
    F_word D lambda Q F SH memory h a j]

end NLAFFTClientResolventStoredSourceSmall
