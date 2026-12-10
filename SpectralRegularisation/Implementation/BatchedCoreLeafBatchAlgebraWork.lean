module

public import SpectralRegularisation.Implementation.BatchedCoreLeafBatchDataWork
public import SpectralRegularisation.Implementation.PolynomialArrayViewFrameWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreLeafBatchAlgebra
open NLABatchedCoreTwoProductData NLABatchedCoreLeafBatchData NLABatchedCoreLeafSourceAlgebra
open NLABatchedCoreLowerSourceIdentity NLABatchedCoreWeightChunkModel
open NLAPolynomialCoefficientArrayView NLABatchedCoreTwoProductWindowReference

theorem right_row_shift (L : Layout) (memory : ℕ → ℝ) (start col inner : ℕ) :
    rowPolynomial memory (L.right+2*(start*L.channels*twicePrecision L))
      (twicePrecision L) (col*L.channels+inner)=
    rowPolynomial memory L.right (twicePrecision L) ((start+col)*L.channels+inner) := by
  unfold rowPolynomial
  congr 1
  funext k
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

theorem sourceLeaf_start_shift (L : Layout) (memory : ℕ → ℝ) (start count : ℕ)
    (hs : start+count≤L.beta) (col : Fin count) :
    sourceLeaf (batchLayout L start count) memory col=
      sourceLeaf L memory ⟨start+col.val,by omega⟩ := by
  unfold sourceLeaf NLABatchedModularCore.weighted NLABatchedModularCore.truncatedGram
  simp only [originalLeft,originalRight,originalWeight,batchLayout,twicePrecision]
  apply congrArg (fun p : Polynomial ℂ => Polynomial.X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun p : Polynomial ℂ => rowPolynomial memory L.weights L.weightCount a.val*p)
  apply congrArg (fun p : Polynomial ℂ => p %ₘ Polynomial.X^L.halfPrecision)
  apply Finset.sum_congr rfl
  intro inner _
  apply congrArg (fun p : Polynomial ℂ =>
    rowPolynomial memory L.left (2*L.halfPrecision) (a.val*L.channels+inner.val)*p)
  exact right_row_shift L memory start col.val inner.val

theorem output_start_shift (L : Layout) (memory : ℕ → ℝ) (start count col k : ℕ) :
    NLABatchedPolynomialJoinGeometry.outputValue (joinLayout (batchLayout L start count)) memory col k=
      NLABatchedPolynomialJoinGeometry.outputValue (joinLayout L) memory (start+col) k := by
  apply Complex.ext <;>
    simp only [NLABatchedPolynomialJoinGeometry.outputValue,NLAPolynomialDegree.readComplex,
      joinLayout,batchLayout] <;> congr 1 <;> ring

theorem sourceLeaf_prefix (L : Layout) (initial memory : ℕ → ℝ) (v : RootValid L)
    (hp : ∀ z,z<L.buffer → memory z=initial z) (col : Fin L.beta) :
    sourceLeaf L memory col=sourceLeaf L initial col := by
  have hw : L.weights+2*(L.alpha*L.weightCount)≤L.buffer := by
    have h:=v.weights_read
    dsimp only [sourceReadEnd,weightLayout] at h
    nlinarith only [h]
  have hv : L.left+2*((L.alpha*L.channels)*twicePrecision L)≤L.buffer := by
    have h:=v.left_read
    dsimp only [sourceReadEnd,leftLayout] at h
    nlinarith only [h]
  have hr : L.right+2*((L.beta*L.channels)*twicePrecision L)≤L.buffer := by
    have h:=v.right_read
    dsimp only [sourceReadEnd,rightLayout] at h
    nlinarith only [h]
  unfold sourceLeaf NLABatchedModularCore.weighted NLABatchedModularCore.truncatedGram
  simp only [originalLeft,originalRight,originalWeight]
  apply congrArg (fun p : Polynomial ℂ => Polynomial.X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a _
  rw [NLAPolynomialArrayViewFrame.row_prefix initial memory L.weights L.alpha L.weightCount
    a.val L.buffer hp hw a.isLt]
  apply congrArg (fun p : Polynomial ℂ => rowPolynomial initial L.weights L.weightCount a.val*p)
  apply congrArg (fun p : Polynomial ℂ => p %ₘ Polynomial.X^L.halfPrecision)
  apply Finset.sum_congr rfl
  intro inner _
  have hA:=Nat.mul_le_mul_right L.channels (show a.val+1≤L.alpha by omega)
  have hC:=Nat.mul_le_mul_right L.channels (show col.val+1≤L.beta by omega)
  have hInner:=inner.isLt
  rw [NLAPolynomialArrayViewFrame.row_prefix initial memory L.left (L.alpha*L.channels)
      (twicePrecision L) (a.val*L.channels+inner.val) L.buffer hp hv (by nlinarith only [hA,hInner]),
    NLAPolynomialArrayViewFrame.row_prefix initial memory L.right (L.beta*L.channels)
      (twicePrecision L) (col.val*L.channels+inner.val) L.buffer hp hr (by nlinarith only [hC,hInner])]

end NLABatchedCoreLeafBatchAlgebra
