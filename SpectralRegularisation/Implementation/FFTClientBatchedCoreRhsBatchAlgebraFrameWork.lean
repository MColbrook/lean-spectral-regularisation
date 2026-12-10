module

/- Attributed source port of BatchedCoreRhsBatchAlgebraFrameWork; original pinned source SHA256 fe5b6d8e38f0eb30d326ce999486d912529ac367c283fb6b98e42032fe308e95. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchAlgebraFrame
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchAlgebra
open NLAFFTClientBatchedPolynomialWindowRowModel NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView NLABatchedCoreTwoProductWindowReference

theorem window_prefix (L : Layout) (start count : ℕ) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z,z<tileBase L → memory z=initial z) (row col : ℕ) :
    windowPolynomial (gatherLayout L start count) memory row col=
      windowPolynomial (gatherLayout L start count) initial row col := by
  unfold windowPolynomial
  congr 1
  funext k
  rw [←expected_complex,←expected_complex]
  rw [expected_prefix (gatherLayout L start count) (tileBase L) initial memory
    (gather_before L start count) hPrefix,
    expected_prefix (gatherLayout L start count) (tileBase L) initial memory
      (gather_before L start count) hPrefix]

theorem product_prefix (L : Layout) (start count : ℕ) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z,z<tileBase L → memory z=initial z) (row col : ℕ) (hr : row<chunks L) :
    batchProduct L start count memory row col=batchProduct L start count initial row col := by
  unfold batchProduct
  apply Finset.sum_congr rfl
  intro inner hi
  have hi' : inner<L.channels := Finset.mem_range.mp hi
  have hm:=Nat.mul_le_mul_right L.channels (show row+1 ≤ chunks L by omega)
  have he : row*L.channels+inner<chunks L*L.channels := by nlinarith only [hm,hi']
  have hSpan : firstBase L+2*((chunks L*L.channels)*twicePrecision L) ≤ tileBase L := by
    have h:=first_before_tile L
    dsimp only [firstEnd,twicePrecision] at *
    nlinarith only [h]
  rw [NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory (firstBase L)
    (chunks L*L.channels) (twicePrecision L) (row*L.channels+inner) (tileBase L) hPrefix hSpan he,
    window_prefix L start count initial memory hPrefix inner col]

theorem contribution_prefix (L : Layout) (start count : ℕ) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z,z<tileBase L → memory z=initial z) (col : ℕ) :
    batchContribution L start count memory col=batchContribution L start count initial col := by
  unfold batchContribution
  apply Finset.sum_congr rfl
  intro row hr
  rw [product_prefix L start count initial memory hPrefix row col (Finset.mem_range.mp hr)]

theorem window_start_shift (L : Layout) (start count : ℕ) (memory : ℕ → ℝ) (row col : ℕ) :
    windowPolynomial (gatherLayout L start count) memory row col=
      windowPolynomial (gatherLayout L 0 L.beta) memory row (start+col) := by
  unfold windowPolynomial
  congr 1
  funext k
  simp [expectedCoefficient,gatherLayout,NLABatchedPolynomialWindowData.available,
    NLABatchedPolynomialWindowData.sourceCursor,NLABatchedPolynomialWindowData.rowBase,
    Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem product_start_shift (L : Layout) (start count : ℕ) (memory : ℕ → ℝ) (row col : ℕ) :
    batchProduct L start count memory row col=batchProduct L 0 L.beta memory row (start+col) := by
  unfold batchProduct
  apply Finset.sum_congr rfl
  intro inner _
  rw [window_start_shift]

theorem contribution_start_shift (L : Layout) (start count : ℕ) (memory : ℕ → ℝ) (col : ℕ) :
    batchContribution L start count memory col=batchContribution L 0 L.beta memory (start+col) := by
  unfold batchContribution
  apply Finset.sum_congr rfl
  intro row _
  rw [product_start_shift]

theorem output_start_shift (L : Layout) (start count : ℕ) (memory : ℕ → ℝ) (col k : ℕ) :
    NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start count) memory col k=
      NLAPolynomialDegree.readComplex memory L.output ((start+col)*L.outputCount+k) := by
  apply Complex.ext <;>
    simp only [NLAFFTClientBatchedPolynomialJoinGeometry.outputValue,NLAPolynomialDegree.readComplex,
      NLAFFTClientBatchedCoreRhsBatchData.joinLayout] <;> congr 1 <;> ring

end NLAFFTClientBatchedCoreRhsBatchAlgebraFrame
