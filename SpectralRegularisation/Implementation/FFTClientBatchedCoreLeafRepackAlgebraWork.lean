module

/- Attributed source port of BatchedCoreLeafRepackAlgebraWork; original pinned source SHA256 40513d39065387dbda028948fc7aba9c1447dbeb3e167a5a45f3e7974de08195. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackDataWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayViewFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackAlgebra
open Polynomial NLABatchedPolynomialSplit NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafSourceAlgebra
open NLAFFTClientBatchedCoreLowerSourceIdentity NLAFFTClientBatchedCoreWeightChunkModel

theorem low_row_from_copy (initial memory : ℕ → ℝ) (h rows source output row : ℕ)
    (hc : NLAStridedRowCopyData.Copied initial memory h (2*h) source output rows h) (hr : row<rows) :
    low h (rowPolynomial memory output (2*h) row)=rowPolynomial initial source h row := by
  apply Polynomial.ext
  intro k
  by_cases hk : k<h
  · have ht : (low h (rowPolynomial memory output (2*h) row)).coeff k=
        (rowPolynomial memory output (2*h) row).coeff k :=
      NLANewtonReciprocal.truncate_coeff_below h _ k hk
    rw [ht,row_coefficient memory output (2*h) row k (by omega),row_coefficient initial source h row k hk]
    apply Complex.ext
    · change memory (output+2*(row*(2*h)+k))=initial (source+2*(row*h+k))
      convert hc row hr (2*k) (by omega) using 1 <;> congr 1 <;> ring
    · change memory (output+2*(row*(2*h)+k)+1)=initial (source+2*(row*h+k)+1)
      convert hc row hr (2*k+1) (by omega) using 1 <;> congr 1 <;> ring
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((low_degree_lt h _).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk)),
      Polynomial.coeff_eq_zero_of_degree_lt ((row_degree initial source h row).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk))]

def packedLeft (L : Layout) (initial : ℕ → ℝ) : Matrix (Fin L.alpha) (Fin L.channels) (Polynomial ℂ) :=
  fun a inner => rowPolynomial initial L.left L.halfPrecision (a.val*L.channels+inner.val)

def packedRight (L : Layout) (initial : ℕ → ℝ) : Matrix (Fin L.beta) (Fin L.channels) (Polynomial ℂ) :=
  fun col inner => rowPolynomial initial L.right L.halfPrecision (col.val*L.channels+inner.val)

def sourcePackedLeaf (L : Layout) (initial : ℕ → ℝ) (col : Fin L.beta) : Polynomial ℂ :=
  X^L.shift*NLABatchedModularCore.weighted (fun a : Fin L.alpha => originalWeight L initial a.val)
    (NLABatchedModularCore.truncatedGram L.halfPrecision (packedLeft L initial) (packedRight L initial)) col

theorem sourceLeaf_from_copies (L : Layout) (initial memory : ℕ → ℝ)
    (hWeights : L.weights+2*(L.alpha*L.weightCount)≤L.buffer)
    (hPrefix : ∀ z,z<L.buffer → memory z=initial z)
    (hLeft : NLAStridedRowCopyData.Copied initial memory L.halfPrecision (twicePrecision L)
      L.left (leftDestination L) (leftRows L) L.halfPrecision)
    (hRight : NLAStridedRowCopyData.Copied initial memory L.halfPrecision (twicePrecision L)
      L.right (rightDestination L) (rightRows L) L.halfPrecision)
    (col : Fin L.beta) : sourceLeaf (leafLayout L) memory col=sourcePackedLeaf L initial col := by
  unfold sourceLeaf sourcePackedLeaf NLABatchedModularCore.weighted NLABatchedModularCore.truncatedGram
  simp only [originalLeft,originalRight,originalWeight,packedLeft,packedRight,leafLayout,twicePrecision]
  apply congrArg (fun p : Polynomial ℂ => X^L.shift*p)
  apply Finset.sum_congr rfl
  intro a _
  rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.weights L.alpha L.weightCount
    a.val L.buffer hPrefix hWeights a.isLt]
  apply congrArg (fun p : Polynomial ℂ => rowPolynomial initial L.weights L.weightCount a.val*p)
  rw [sum_modByMonic,sum_modByMonic]
  apply Finset.sum_congr rfl
  intro inner _
  have hA:=Nat.mul_le_mul_right L.channels (show a.val+1≤L.alpha by omega)
  have hC:=Nat.mul_le_mul_right L.channels (show col.val+1≤L.beta by omega)
  have hInner:=inner.isLt
  have hAR : a.val*L.channels+inner.val<leftRows L := by
    dsimp only [leftRows]
    nlinarith only [hA,hInner]
  have hCR : col.val*L.channels+inner.val<rightRows L := by
    dsimp only [rightRows]
    nlinarith only [hC,hInner]
  calc
    _ = (low L.halfPrecision (rowPolynomial memory (leftDestination L) (2*L.halfPrecision) (a.val*L.channels+inner.val))*
        low L.halfPrecision (rowPolynomial memory (rightDestination L) (2*L.halfPrecision) (col.val*L.channels+inner.val))) %ₘ X^L.halfPrecision :=
      (low_product_mod L.halfPrecision _ _).symm
    _ = _ := by
      rw [low_row_from_copy initial memory L.halfPrecision (leftRows L) L.left (leftDestination L)
          (a.val*L.channels+inner.val) hLeft hAR,
        low_row_from_copy initial memory L.halfPrecision (rightRows L) L.right (rightDestination L)
          (col.val*L.channels+inner.val) hRight hCR]

end NLAFFTClientBatchedCoreLeafRepackAlgebra
