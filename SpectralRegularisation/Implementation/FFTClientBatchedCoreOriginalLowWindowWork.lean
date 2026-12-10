module

/- Attributed source port of BatchedCoreOriginalLowWindowWork; original pinned source SHA256 9b7cf5e5775f79d88152ce86646f61dd47578bc1615406e85b35cde73978791c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLowerCanonicalAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreOriginalLowWindow
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedPolynomialWindowRowModel NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView NLABatchedPolynomialSplit

theorem left_window_low (L : Layout) (initial : ℕ → ℝ) (row col : ℕ)
    (hr : row<L.alpha) (hc : col<L.channels) :
    windowPolynomial (leftLayout L) initial row col=
      low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (row*L.channels+col)) := by
  have hStride : L.halfPrecision ≤ L.channels*twicePrecision L := by
    have h:=Nat.mul_le_mul_right (twicePrecision L) (show 1 ≤ L.channels by omega)
    dsimp only [twicePrecision] at *
    nlinarith only [h]
  have hRows:=Nat.mul_le_mul_right (L.channels*twicePrecision L) (show row+1 ≤ L.alpha by omega)
  have hTotal : row*(L.channels*twicePrecision L)+L.halfPrecision ≤ L.alpha*(L.channels*twicePrecision L) := by
    nlinarith only [hRows,hStride]
  have hav : NLABatchedPolynomialWindowData.available (leftLayout L) row=L.halfPrecision := by
    simp only [NLABatchedPolynomialWindowData.available,leftLayout,Nat.zero_add]
    apply Nat.min_eq_left
    omega
  apply Polynomial.ext
  intro k
  by_cases hk : k<L.halfPrecision
  · have hLow : (low L.halfPrecision (rowPolynomial initial L.left (twicePrecision L) (row*L.channels+col))).coeff k=
        (rowPolynomial initial L.left (twicePrecision L) (row*L.channels+col)).coeff k :=
      NLANewtonReciprocal.truncate_coeff_below L.halfPrecision _ k hk
    rw [window_coefficient,if_pos (show k<(leftLayout L).outCount from hk),hLow,
      row_coefficient initial L.left (twicePrecision L) (row*L.channels+col) k (by dsimp [twicePrecision];omega)]
    unfold expectedCoefficient
    have hTest : (leftLayout L).rowStart+row<(leftLayout L).sourceRows ∧
      (leftLayout L).colStart+col<(leftLayout L).sourceCols ∧ (leftLayout L).shift≤k ∧
      k<(leftLayout L).shift+NLABatchedPolynomialWindowData.available (leftLayout L) row := by
      refine ⟨?_,?_,Nat.zero_le _,?_⟩
      · simpa only [leftLayout,Nat.zero_add] using hr
      · simpa only [leftLayout,Nat.zero_add] using hc
      · change k<0+NLABatchedPolynomialWindowData.available (leftLayout L) row
        rwa [Nat.zero_add,hav]
    rw [if_pos hTest]
    apply Complex.ext <;>
      simp only [NLAPolynomialDegree.readComplex,NLABatchedPolynomialWindowData.sourceCursor,
        NLABatchedPolynomialWindowData.rowBase,leftLayout,Nat.sub_zero] <;> congr 1 <;> ring
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((left_degree L initial row col).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk)),
      Polynomial.coeff_eq_zero_of_degree_lt ((low_degree_lt L.halfPrecision _).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk))]

theorem right_window_low (L : Layout) (initial : ℕ → ℝ) (row col : ℕ)
    (hr : row<L.channels) (hc : col<L.beta) :
    windowPolynomial (rightLayout L) initial row col=
      low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col*L.channels+row)) := by
  have hRows:=Nat.mul_le_mul_right (twicePrecision L) (show row+1 ≤ L.channels by omega)
  have hTotal : row*twicePrecision L+L.halfPrecision ≤ L.channels*twicePrecision L := by
    dsimp only [twicePrecision] at *
    nlinarith only [hRows]
  have hav : NLABatchedPolynomialWindowData.available (rightLayout L) row=L.halfPrecision := by
    simp only [NLABatchedPolynomialWindowData.available,rightLayout,Nat.zero_add]
    apply Nat.min_eq_left
    omega
  apply Polynomial.ext
  intro k
  by_cases hk : k<L.halfPrecision
  · have hLow : (low L.halfPrecision (rowPolynomial initial L.right (twicePrecision L) (col*L.channels+row))).coeff k=
        (rowPolynomial initial L.right (twicePrecision L) (col*L.channels+row)).coeff k :=
      NLANewtonReciprocal.truncate_coeff_below L.halfPrecision _ k hk
    rw [window_coefficient,if_pos (show k<(rightLayout L).outCount from lt_of_lt_of_le hk (right_count_bounds L).1),hLow,
      row_coefficient initial L.right (twicePrecision L) (col*L.channels+row) k (by dsimp [twicePrecision];omega)]
    unfold expectedCoefficient
    have hTest : (rightLayout L).rowStart+row<(rightLayout L).sourceRows ∧
      (rightLayout L).colStart+col<(rightLayout L).sourceCols ∧ (rightLayout L).shift≤k ∧
      k<(rightLayout L).shift+NLABatchedPolynomialWindowData.available (rightLayout L) row := by
      refine ⟨?_,?_,Nat.zero_le _,?_⟩
      · simpa only [rightLayout,Nat.zero_add] using hr
      · simpa only [rightLayout,Nat.zero_add] using hc
      · change k<0+NLABatchedPolynomialWindowData.available (rightLayout L) row
        rwa [Nat.zero_add,hav]
    rw [if_pos hTest]
    apply Complex.ext <;>
      simp only [NLAPolynomialDegree.readComplex,NLABatchedPolynomialWindowData.sourceCursor,
        NLABatchedPolynomialWindowData.rowBase,rightLayout,Nat.sub_zero] <;> congr 1 <;> ring
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((right_degree L initial row col).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk)),
      Polynomial.coeff_eq_zero_of_degree_lt ((low_degree_lt L.halfPrecision _).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk))]

end NLAFFTClientBatchedCoreOriginalLowWindow
