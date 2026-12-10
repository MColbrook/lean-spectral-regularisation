module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairWordFramesWork; original source SHA256
08d6e86df95fd008fdf686e88d1496fed4e1894c9d1994a8e8dcfecc102c136a. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairGeometryWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairWordFrames
open NLAPolynomialDegree NLAGeneralRectangularProductWords NLAFFTClientResolventQueryCofactorFrames
open NLAFFTClientResolventCofactorPairGeometry

theorem flat_index_lt (rows cols row col : ℕ) (hr : row < rows) (hc : col < cols) : row*cols+col < rows*cols := by
  have h:=Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hr)
  nlinarith only [h,hc]

theorem entryValue_congr_prefix (rows inner cols K L row col bound : ℕ) (memory original : ℕ→ℝ)
    (hr : row < rows) (hc : col < cols) (hK : K+2*rows*inner ≤ bound) (hL : L+2*inner*cols ≤ bound)
    (hm : ∀x,x < bound → memory x=original x) :
    entryValue memory cols inner K L row col=entryValue original cols inner K L row col := by
  unfold entryValue
  apply Finset.sum_congr rfl
  intro a ha
  have hIndex : a < inner := Finset.mem_range.mp ha
  rw [readComplex_before memory original K (rows*inner) bound (row*inner+a)
      (by simpa only [Nat.mul_assoc] using hK) (flat_index_lt rows inner row a hr hIndex) hm,
    readComplex_before memory original L (inner*cols) bound (a*cols+col)
      (by simpa only [Nat.mul_assoc] using hL) (flat_index_lt inner cols a col hIndex hc) hm]

theorem away_of_prefix (n count lambda queries bound : ℕ) (memory original : ℕ→ℝ)
    (hl : lambda+2*n ≤ bound) (hq : queries+2*count ≤ bound)
    (hm : ∀x,x < bound → memory x=original x)
    (hAway : ∀j,j < count → ∀i,i < n → readComplex original queries j≠readComplex original lambda i) :
    ∀j,j < count → ∀i,i < n → readComplex memory queries j≠readComplex memory lambda i := by
  intro j hj i hi
  rw [readComplex_before memory original queries count bound j hq hj hm,
    readComplex_before memory original lambda n bound i hl hi hm]
  exact hAway j hj i hi

theorem right_payload_end (radix n r s count S B : ℕ) :
    rightBase radix n r s count S B+2*r*count=rightEnd radix n r s count S B := by
  simp only [rightBase,rightEnd,NLAFFTClientResolventQueryCofactorGeometry.vectorBase,
    NLAFFTClientResolventQueryCofactorGeometry.finalEnd,↓reduceIte]
  ring

theorem left_payload_before_end (radix n r s count S B : ℕ) :
    leftBase radix n r s count S B+2*count*s ≤ finalEnd radix n r s count S B := by
  change NLAFFTClientResolventQueryCofactorGeometry.smallEnd radix n s count (rightEnd radix n r s count S B)+2*count*s ≤
    NLASelectedCofactorBatchLayout.finalEnd count s
      (NLAFFTClientResolventQueryCofactorGeometry.smallEnd radix n s count (rightEnd radix n r s count S B))
  exact NLASelectedCofactorBatchLayout.finalEnd_ge_work count s
    (NLAFFTClientResolventQueryCofactorGeometry.smallEnd radix n s count (rightEnd radix n r s count S B))

end NLAFFTClientResolventCofactorPairWordFrames
