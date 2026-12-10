module

/- Attributed source port of BatchedCoreStoppedCanonicalWork; original pinned source SHA256 fb8f481270ab2a4d1d9599a736e3ddb92046ddb3b92251424e47e2a8e9302090. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootWork

@[expose] public section

/-! Ordinary one-channel rows, with the modular reduction performed before
multiplication by the original weight. This is the stopped-core identity,
not the yet-unexecuted outer Cauchy preprocessing or arbitrary-order padding. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCanonical
open Polynomial
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedCoreLeafRepackAlgebra NLAFFTClientPolynomialCoefficientArrayView
open scoped BigOperators

theorem sourcePackedLeaf_one (L : Layout) (hChannel : L.channels=1) (memory : ℕ → ℝ) (col : Fin L.beta) :
    sourcePackedLeaf L memory col=X^L.shift*
      ∑ a : Fin L.alpha,originalWeight L memory a.val*
        ((rowPolynomial memory L.left L.halfPrecision a.val*
          rowPolynomial memory L.right L.halfPrecision col.val) %ₘ X^L.halfPrecision) := by
  unfold sourcePackedLeaf NLABatchedModularCore.weighted NLABatchedModularCore.truncatedGram
  apply congrArg (fun p : Polynomial ℂ => X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun p : Polynomial ℂ => originalWeight L memory a.val*p)
  dsimp only [packedLeft,packedRight]
  have he : (∑ inner : Fin L.channels,
      rowPolynomial memory L.left L.halfPrecision (a.val*L.channels+inner.val)*
      rowPolynomial memory L.right L.halfPrecision (col.val*L.channels+inner.val))=
      rowPolynomial memory L.left L.halfPrecision a.val*
        rowPolynomial memory L.right L.halfPrecision col.val := by
    rw [hChannel]
    simp only [Fin.sum_univ_one,Fin.val_zero,Nat.mul_one,Nat.add_zero]
  rw [he]

end NLAFFTClientBatchedCoreStoppedCanonical
