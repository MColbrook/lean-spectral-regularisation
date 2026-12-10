module

/- Attributed source port of BatchedCoreStoppedRowsTransferWork; original pinned source SHA256 b173569395c1833d56af666d5850e09580e405f1acec8b48d528a768a9a2a34b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSourceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedRowsTransfer
open Polynomial NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientBatchedCoreCrossPackingCoefficient

theorem left_rows_prefix (initial before memory : ℕ → ℝ) (source output entries h boundary : ℕ)
    (hm : ∀ z,z<boundary → before z=initial z)
    (hs : source+2*(entries*(2*h)) ≤ boundary)
    (hp : Rows memory output (2*entries) h
      (leftChild h (fun row=>rowPolynomial before source (2*h) row))) :
    Rows memory output (2*entries) h
      (leftChild h (fun row=>rowPolynomial initial source (2*h) row)) := by
  intro row hr k hk
  have hd : row/2<entries :=
    (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
  have he:=NLAFFTClientPolynomialArrayViewFrame.row_prefix initial before source entries (2*h)
    (row/2) boundary hm hs hd
  have hc:=hp row hr k hk
  simp only [leftChild] at hc ⊢
  rw [he] at hc
  exact hc

theorem right_rows_prefix (initial before memory : ℕ → ℝ) (source output entries h boundary : ℕ)
    (hm : ∀ z,z<boundary → before z=initial z)
    (hs : source+2*(entries*(2*h)) ≤ boundary)
    (hp : Rows memory output (2*entries) h
      (rightChild h (fun row=>rowPolynomial before source (2*h) row))) :
    Rows memory output (2*entries) h
      (rightChild h (fun row=>rowPolynomial initial source (2*h) row)) := by
  intro row hr k hk
  have hd : row/2<entries :=
    (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
  have he:=NLAFFTClientPolynomialArrayViewFrame.row_prefix initial before source entries (2*h)
    (row/2) boundary hm hs hd
  have hc:=hp row hr k hk
  simp only [rightChild] at hc ⊢
  rw [he] at hc
  exact hc

theorem weights_prefix (L : Layout) (initial memory : ℕ → ℝ) (boundary : ℕ)
    (hm : ∀ z,z<boundary → memory z=initial z)
    (hs : L.weights+2*(L.alpha*L.weightCount) ≤ boundary) :
    ∀ a<L.alpha,originalWeight L memory a=originalWeight L initial a := by
  intro a ha
  exact NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.weights L.alpha L.weightCount
    a boundary hm hs ha

end NLAFFTClientBatchedCoreStoppedRowsTransfer
