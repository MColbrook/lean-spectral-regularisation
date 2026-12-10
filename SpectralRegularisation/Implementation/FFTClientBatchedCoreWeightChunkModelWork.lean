module

/- Attributed source port of BatchedCoreWeightChunkModelWork; original pinned source SHA256 ea07ecc885ed4c773bdf1883f286bb27771efaf1910eb01c593660028b6f04c4. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialWindowRowModelWork
public import SpectralRegularisation.Implementation.BatchedPolynomialReshapeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedPolynomialWindowRowModel
open NLABatchedPolynomialWindowData NLABatchedPolynomialWindowCoefficient
open NLAFFTClientPolynomialCoefficientArrayView

def originalWeight (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (initial : ℕ → ℝ) (col : ℕ) : Polynomial ℂ :=
  rowPolynomial initial L.weights L.weightCount col

theorem weight_chunk (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (initial : ℕ → ℝ) (row col : ℕ)
    (hr : row<chunks L) (hc : col<L.alpha) :
    windowPolynomial (weightLayout L) initial row col=
      NLAFixedArityToom.chunk (originalWeight L initial col) L.halfPrecision row := by
  change Polynomial.ofFn L.halfPrecision (fun k => expectedCoefficient (weightLayout L) initial row col k.val)=
    Polynomial.ofFn L.halfPrecision (fun k => (originalWeight L initial col).coeff (L.halfPrecision*row+k.val))
  apply congrArg (Polynomial.ofFn L.halfPrecision)
  funext k
  by_cases hkM : L.halfPrecision*row+k.val<L.weightCount
  · have hkM' : row*L.halfPrecision+k.val<L.weightCount := by simpa only [Nat.mul_comm row L.halfPrecision] using hkM
    have hav : k.val<available (weightLayout L) row := by
      simp only [available,weightLayout,Nat.zero_add]
      apply Nat.lt_min.mpr
      exact ⟨k.isLt,by omega⟩
    have hTest : (weightLayout L).rowStart+row<(weightLayout L).sourceRows ∧
        (weightLayout L).colStart+col<(weightLayout L).sourceCols ∧
        (weightLayout L).shift ≤ k.val ∧ k.val<(weightLayout L).shift+available (weightLayout L) row := by
      simpa only [weightLayout,Nat.zero_add] using
        (show row<chunks L ∧ col<L.alpha ∧ 0 ≤ k.val ∧ k.val<available (weightLayout L) row from ⟨hr,hc,Nat.zero_le _,hav⟩)
    rw [expectedCoefficient,if_pos hTest,originalWeight,row_coefficient initial L.weights L.weightCount col _ hkM]
    apply Complex.ext <;>
      simp only [sourceCursor,rowBase,weightLayout,NLAPolynomialDegree.readComplex,Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] <;>
      congr 1 <;> ring
  · have hNot : ¬((weightLayout L).rowStart+row<(weightLayout L).sourceRows ∧
        (weightLayout L).colStart+col<(weightLayout L).sourceCols ∧
        (weightLayout L).shift ≤ k.val ∧ k.val<(weightLayout L).shift+available (weightLayout L) row) := by
      intro h
      have hav : k.val<available (weightLayout L) row := by simpa only [weightLayout,Nat.zero_add] using h.2.2.2
      have hb : available (weightLayout L) row ≤ L.weightCount-row*L.halfPrecision := by
        simp only [available,weightLayout,Nat.zero_add]
        exact Nat.min_le_right _ _
      have hSum : row*L.halfPrecision+k.val<L.weightCount := by omega
      exact hkM (by simpa only [Nat.mul_comm row L.halfPrecision] using hSum)
    rw [expectedCoefficient,if_neg hNot]
    apply Eq.symm
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (row_degree initial L.weights L.weightCount col).trans_le
      (by exact_mod_cast Nat.le_of_not_gt hkM)

theorem original_weight_degree_cover (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (initial : ℕ → ℝ)
    (hPrecision : 0<L.halfPrecision) (col : ℕ) :
    (originalWeight L initial col).degree<((chunks L*L.halfPrecision:ℕ):WithBot ℕ) := by
  have cover:=NLAThinProductBlocking.blockCount_cover L.weightCount L.halfPrecision hPrecision
  exact (row_degree initial L.weights L.weightCount col).trans_le (by exact_mod_cast cover)

theorem joined_weight_chunks (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (initial : ℕ → ℝ)
    (hPrecision : 0<L.halfPrecision) :
    NLABatchedPolynomialReshape.joinRows L.halfPrecision
      (fun (row : Fin (chunks L)) (col : Fin L.alpha) => windowPolynomial (weightLayout L) initial row.val col.val)=
      (fun col : Fin L.alpha => originalWeight L initial col.val) := by
  have hMatrix : (fun (row : Fin (chunks L)) (col : Fin L.alpha) => windowPolynomial (weightLayout L) initial row.val col.val)=
      NLABatchedPolynomialReshape.chunkRows L.halfPrecision (chunks L)
        (fun col : Fin L.alpha => originalWeight L initial col.val) := by
    funext row col
    exact weight_chunk L initial row.val col.val row.isLt col.isLt
  rw [hMatrix]
  apply NLABatchedPolynomialReshape.join_chunkRows
  intro col
  exact original_weight_degree_cover L initial hPrecision col.val

end NLAFFTClientBatchedCoreWeightChunkModel
