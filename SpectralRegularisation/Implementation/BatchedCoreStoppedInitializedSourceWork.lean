module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedZeroExecutionWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedCanonicalWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedInitializedSource
open Polynomial NLAPolynomialCoefficientArrayView NLABatchedCoreTwoProductData
open NLABatchedCoreWeightChunkModel NLABatchedCoreLeafRepackAlgebra
open NLABatchedCoreStoppedRootStorage NLABatchedCoreStoppedCanonical
open scoped BigOperators

theorem packed_prefix (L : Layout) (v : RootStorage L) (initial memory : ℕ → ℝ)
    (hm : ∀ z,z<L.buffer → memory z=initial z) (col : Fin L.beta) :
    sourcePackedLeaf L memory col=sourcePackedLeaf L initial col := by
  rw [sourcePackedLeaf_one L v.initial_channel memory col,
    sourcePackedLeaf_one L v.initial_channel initial col]
  apply congrArg (fun p : Polynomial ℂ => X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a _
  have hs:=original_sources_before L v
  have hu:=NLAPolynomialArrayViewFrame.row_prefix initial memory L.weights L.alpha L.weightCount
    a.val L.buffer hm hs.1 a.isLt
  have hv:=NLAPolynomialArrayViewFrame.row_prefix initial memory L.left L.alpha L.halfPrecision
    a.val L.buffer hm hs.2.1 a.isLt
  have hw:=NLAPolynomialArrayViewFrame.row_prefix initial memory L.right L.beta L.halfPrecision
    col.val L.buffer hm hs.2.2 col.isLt
  change rowPolynomial memory L.weights L.weightCount a.val*
      ((rowPolynomial memory L.left L.halfPrecision a.val*
        rowPolynomial memory L.right L.halfPrecision col.val)%ₘX^L.halfPrecision)=_
  rw [hu,hv,hw]
  rfl

theorem buffer_before_output (L : Layout) (v : RootStorage L) : L.buffer ≤ L.output := by
  have hb:=buffer_before_common L
  have ho:=v.temporary_before_output
  omega

end NLABatchedCoreStoppedInitializedSource
