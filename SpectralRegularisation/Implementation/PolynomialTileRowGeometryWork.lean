module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileRowGeometry
open NLAPolynomialTileAccumulateData NLAPolynomialTileAccumulateState

theorem word_before_cap (L : Layout) (cap row col k bit : ℕ)
    (hr : row < L.rows) (hc : col < L.cols) (hk : k < L.count) (hb : bit < 2)
    (hBefore : L.output+2*(L.rows*rowStride L) ≤ cap) :
    L.output+2*((row*L.cols+col)*L.count+k)+bit < cap := by
  have hCols:=Nat.mul_le_mul_right L.count (show col+1 ≤ L.cols by omega)
  have hWithin : col*L.count+k+1 ≤ rowStride L := by
    dsimp only [rowStride]
    nlinarith only [hCols,hk]
  have hRows:=Nat.mul_le_mul_right (rowStride L) (show row+1 ≤ L.rows by omega)
  have hAddr : L.output+2*((row*L.cols+col)*L.count+k)+bit=
      L.output+2*(row*rowStride L)+2*(col*L.count+k)+bit := by dsimp only [rowStride];ring
  rw [hAddr]
  nlinarith only [hWithin,hRows,hb,hBefore]

theorem word_outside_written (L : Layout) (row col k bit : ℕ)
    (hc : col < L.cols) (hk : k < L.count) (hb : bit < 2)
    (hOutside : row < L.rowStart ∨ L.rowStart+copiedRows L ≤ row) :
    L.output+2*((row*L.cols+col)*L.count+k)+bit < destinationStart L ∨
      destinationStart L+copiedRows L*(2*rowStride L) ≤
        L.output+2*((row*L.cols+col)*L.count+k)+bit := by
  have hCols:=Nat.mul_le_mul_right L.count (show col+1 ≤ L.cols by omega)
  have hWithin : col*L.count+k+1 ≤ rowStride L := by
    dsimp only [rowStride]
    nlinarith only [hCols,hk]
  have hAddr : L.output+2*((row*L.cols+col)*L.count+k)+bit=
      L.output+2*(row*rowStride L)+2*(col*L.count+k)+bit := by dsimp only [rowStride];ring
  rw [hAddr]
  dsimp only [destinationStart]
  rcases hOutside with hOutside|hOutside
  · have hRows:=Nat.mul_le_mul_right (rowStride L) (show row+1 ≤ L.rowStart by omega)
    left
    nlinarith only [hWithin,hRows,hb]
  · have hRows:=Nat.mul_le_mul_right (rowStride L) hOutside
    right
    nlinarith only [hRows,Nat.zero_le (col*L.count+k),Nat.zero_le bit]

theorem coefficient_outside_written (L : Layout) (initial memory : ℕ → ℝ)
    (cap row col k : ℕ) (hr : row < L.rows) (hc : col < L.cols) (hk : k < L.count)
    (hBefore : L.output+2*(L.rows*rowStride L) ≤ cap)
    (hOutside : row < L.rowStart ∨ L.rowStart+copiedRows L ≤ row)
    (hFrame : ∀ z, (z < destinationStart L ∨ destinationStart L+copiedRows L*(2*rowStride L) ≤ z) →
      z < cap → memory z=initial z) :
    coefficient memory L.output L.cols L.count row col k=
      coefficient initial L.output L.cols L.count row col k := by
  apply Complex.ext
  · exact hFrame _ (word_outside_written L row col k 0 hc hk (by decide) hOutside)
      (word_before_cap L cap row col k 0 hr hc hk (by decide) hBefore)
  · exact hFrame _ (word_outside_written L row col k 1 hc hk (by decide) hOutside)
      (word_before_cap L cap row col k 1 hr hc hk (by decide) hBefore)

end NLAPolynomialTileRowGeometry
