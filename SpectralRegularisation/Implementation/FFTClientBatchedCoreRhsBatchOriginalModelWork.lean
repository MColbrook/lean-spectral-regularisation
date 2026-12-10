module

/- Attributed source port of BatchedCoreRhsBatchOriginalModelWork; original pinned source SHA256 558ee62a42ce422f2b9812915a3bcecdda730fdfe040682faaabd5f2d3ea6eff. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchAlgebraFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchOriginalModel
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchAlgebra
open NLAFFTClientBatchedPolynomialWindowRowModel NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedPolynomialProductRowModel

theorem full_window_available (L : Layout) (row col : ℕ) (hr : row<L.channels) (hc : col<L.beta) :
    NLABatchedPolynomialWindowData.available (gatherLayout L 0 L.beta) row=twicePrecision L := by
  have hStride : twicePrecision L ≤ L.beta*twicePrecision L := by
    have h:=Nat.mul_le_mul_right (twicePrecision L) (show 1 ≤ L.beta by omega)
    simpa only [one_mul] using h
  have hRows:=Nat.mul_le_mul_right (L.beta*twicePrecision L) (show row+1 ≤ L.channels by omega)
  simp only [NLABatchedPolynomialWindowData.available,gatherLayout,Nat.zero_add]
  apply Nat.min_eq_left
  have hTotal : row*(L.beta*twicePrecision L)+twicePrecision L ≤ L.channels*(L.beta*twicePrecision L) := by
    nlinarith only [hStride,hRows]
  omega

theorem full_window_row (L : Layout) (memory : ℕ → ℝ) (row col : ℕ)
    (hr : row<L.channels) (hc : col<L.beta) :
    windowPolynomial (gatherLayout L 0 L.beta) memory row col=
      rowPolynomial memory (rightBase L) (twicePrecision L) (row*L.beta+col) := by
  unfold windowPolynomial rowPolynomial
  congr 1
  funext k
  unfold expectedCoefficient
  have hav:=full_window_available L row col hr hc
  have hg : (gatherLayout L 0 L.beta).rowStart+row<(gatherLayout L 0 L.beta).sourceRows ∧
      (gatherLayout L 0 L.beta).colStart+col<(gatherLayout L 0 L.beta).sourceCols ∧
      (gatherLayout L 0 L.beta).shift ≤ k.val ∧
      k.val<(gatherLayout L 0 L.beta).shift+NLABatchedPolynomialWindowData.available (gatherLayout L 0 L.beta) row := by
    refine ⟨?_,?_,Nat.zero_le _,?_⟩
    · simpa only [gatherLayout,Nat.zero_add] using hr
    · simpa only [gatherLayout,Nat.zero_add] using hc
    · change k.val<0+NLABatchedPolynomialWindowData.available (gatherLayout L 0 L.beta) row
      rw [Nat.zero_add,hav]
      exact k.isLt
  rw [if_pos hg]
  apply Complex.ext <;>
    simp only [NLAPolynomialDegree.readComplex,NLABatchedPolynomialWindowData.sourceCursor,
      NLABatchedPolynomialWindowData.rowBase,gatherLayout,Nat.sub_zero] <;> congr 1 <;> ring

def originalContribution (L : Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  ∑ row∈Finset.range (chunks L), Polynomial.X^(L.shift+row*L.halfPrecision)*
    prefixPolynomial (triplePrecision L)
      (∑ inner∈Finset.range L.channels,firstProduct L initial row inner*
        windowPolynomial (rightLayout L) initial inner col)

theorem contribution_from_first (L : Layout) (original memory : ℕ → ℝ) (hMode : L.mode=0)
    (hFirst : ∀ row<chunks L,∀ col<L.channels,
      rowPolynomial memory (firstBase L) (twicePrecision L) (row*L.channels+col)=firstProduct L original row col)
    (hRight : NLABatchedPolynomialWindowData.Completed (rightLayout L) memory original
      ((rightLayout L).outRows*(rightLayout L).outCols))
    (col : ℕ) (hc : col<L.beta) :
    batchContribution L 0 L.beta memory col=originalContribution L original col := by
  unfold batchContribution originalContribution
  apply Finset.sum_congr rfl
  intro row hr
  congr 2
  unfold batchProduct
  apply Finset.sum_congr rfl
  intro inner hi
  have hi' : inner<L.channels := Finset.mem_range.mp hi
  have hW:=gathered_row (rightLayout L) original memory inner col hRight hi' hc
  have hW' : rowPolynomial memory (rightBase L) (twicePrecision L) (inner*L.beta+col)=
      windowPolynomial (rightLayout L) original inner col := by
    simpa only [rightLayout,rightCount,if_pos hMode] using hW
  rw [hFirst row (Finset.mem_range.mp hr) inner hi',full_window_row L memory inner col hi' hc,hW']

end NLAFFTClientBatchedCoreRhsBatchOriginalModel
