module

/- Attributed source port of BatchedCoreStoppedSplitIdentityWork; original pinned source SHA256 ee468744056d28cea5d9b0000d873ea87de289dbdd04e00aad60a5a158af1e24. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSourceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedSplitIdentity
open Polynomial NLABatchedPolynomialSplit NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedCoreLowerSourceIdentity NLAFFTClientBatchedCoreLeafRepackAlgebra
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientBatchedCoreCrossPackingCoefficient
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedAlgebra NLAFFTClientBatchedCoreStoppedSource

theorem lower_source_ranges (L : Layout) (memory : ℕ → ℝ) (col : Fin L.beta) :
    sourceLower L memory col=
      weightedLower L.alpha L.channels L.halfPrecision L.shift
        (fun a=>originalWeight L memory a)
        (fun a t=>rowPolynomial memory L.left (twicePrecision L) (a*L.channels+t))
        (fun a t=>rowPolynomial memory L.right (twicePrecision L) (a*L.channels+t)) col.val := by
  unfold sourceLower weightedLower NLABatchedModularCore.weighted
  simp only [Matrix.mul_apply,Matrix.transpose_apply,NLABatchedModularCore.lowMatrix,
    originalLeft,originalRight]
  apply congrArg (fun p : Polynomial ℂ=>X^L.shift*p)
  calc
    _ = ∑ a : Fin L.alpha,originalWeight L memory a.val*
        (∑ t∈Finset.range L.channels,
          low L.halfPrecision (rowPolynomial memory L.left (twicePrecision L) (a.val*L.channels+t))*
          low L.halfPrecision (rowPolynomial memory L.right (twicePrecision L) (col.val*L.channels+t))) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun t=>
        low L.halfPrecision (rowPolynomial memory L.left (twicePrecision L) (a.val*L.channels+t))*
        low L.halfPrecision (rowPolynomial memory L.right (twicePrecision L) (col.val*L.channels+t))) L.channels]
    _ = _ := Fin.sum_univ_eq_sum_range (fun a=>originalWeight L memory a*
      (∑ t∈Finset.range L.channels,
        low L.halfPrecision (rowPolynomial memory L.left (twicePrecision L) (a*L.channels+t))*
        low L.halfPrecision (rowPolynomial memory L.right (twicePrecision L) (col.val*L.channels+t)))) L.alpha

/- The Rows premises below are the actual cross kernel's postconditions.
They are proof-local intermediate facts, not an ordinary caller input or
an executable polynomial/trace oracle. -/
theorem cross_source_split (L : Layout) (g h shift vs ws vo wo : ℕ)
    (initial memory : ℕ → ℝ)
    (hWeights : ∀ a<L.alpha,originalWeight L memory a=originalWeight L initial a)
    (hV : Rows memory vo (L.alpha*(2*g)) h
      (leftChild h (fun row=>rowPolynomial initial vs (2*h) row)))
    (hW : Rows memory wo (L.beta*(2*g)) h
      (rightChild h (fun row=>rowPolynomial initial ws (2*h) row)))
    (col : Fin L.beta) :
    sourcePackedLeaf (currentLayout L g (2*h) shift vs ws) initial col=
      sourceLower (lowerLayout L g h shift vs ws) initial col+
        sourcePackedLeaf (currentLayout L (2*g) h (shift+h) vo wo) memory col := by
  rw [packed_source_ranges (currentLayout L g (2*h) shift vs ws) initial col,
    lower_source_ranges (lowerLayout L g h shift vs ws) initial col,
    packed_source_ranges (currentLayout L (2*g) h (shift+h) vo wo) memory col]
  change weightedTruncated L.alpha g (2*h) shift (fun a=>originalWeight L initial a)
      (fun a t=>rowPolynomial initial vs (2*h) (a*g+t))
      (fun a t=>rowPolynomial initial ws (2*h) (a*g+t)) col.val=
    weightedLower L.alpha g h shift (fun a=>originalWeight L initial a)
      (fun a t=>rowPolynomial initial vs (2*h) (a*g+t))
      (fun a t=>rowPolynomial initial ws (2*h) (a*g+t)) col.val+
    weightedTruncated L.alpha (2*g) h (shift+h) (fun a=>originalWeight L memory a)
      (fun a t=>rowPolynomial memory vo h (a*(2*g)+t))
      (fun a t=>rowPolynomial memory wo h (a*(2*g)+t)) col.val
  rw [weighted_split]
  congr 1
  unfold weightedTruncated
  apply congrArg (fun p : Polynomial ℂ=>X^(shift+h)*p)
  apply Finset.sum_congr rfl
  intro a ha
  dsimp only
  rw [hWeights a (Finset.mem_range.mp ha)]
  apply congrArg (fun p : Polynomial ℂ=>originalWeight L initial a*p)
  apply congrArg (fun p : Polynomial ℂ=>p%ₘX^h)
  apply Finset.sum_congr rfl
  intro t ht
  rw [cross_left_word_identity initial memory vs vo L.alpha g h a t
      (Finset.mem_range.mp ha) (Finset.mem_range.mp ht) hV,
    cross_right_word_identity initial memory ws wo L.beta g h col.val t
      col.isLt (Finset.mem_range.mp ht) hW]

end NLAFFTClientBatchedCoreStoppedSplitIdentity
