module

public import SpectralRegularisation.Implementation.PolynomialProductTileStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTileAlgebra
open NLAPolynomialProductTileData NLAPolynomialProductTileState

def productPolynomial (L : Layout) (memory : ℕ → ℝ) : ℕ → ℕ → Polynomial ℂ :=
  NLAPolynomialMatrixCoefficientAlgebra.productPolynomial
    (NLAPolynomialCoefficientArrayView.matrixPolynomial memory L.left L.order L.inputCount)
    (NLAPolynomialCoefficientArrayView.matrixPolynomial memory L.right L.order L.inputCount) L.order

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ row < NLAPolynomialTileAccumulateData.copiedRows (accumulateLayout L),
    ∀ col < L.cols, ∀ k < L.keep,
      NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep (L.rowStart+row) col k=
        NLAPolynomialTileAccumulateState.coefficient initial L.output L.cols L.keep (L.rowStart+row) col k+
        (productPolynomial L initial row col).coeff k

theorem crop_product_coefficient (L : Layout) (initial productMemory croppedMemory : ℕ → ℝ)
    (hProduct : NLAPolynomialArrayInterpolationReconstruct.Coefficients productMemory
      (coefficientBase L) (cells L) (samples L)
      (NLAPolynomialMatrixCoefficientAlgebra.flatPolynomial (productPolynomial L initial) L.order))
    (hCrop : NLABatchedPolynomialWindowData.Completed (cropLayout L) croppedMemory productMemory (cells L))
    (row col k : ℕ) (hr : row < L.order) (hc : col < L.order)
    (hk : k < L.keep) (hKeep : L.keep ≤ samples L) :
    NLAPolynomialTileAccumulateState.coefficient croppedMemory (cropBase L) L.order L.keep row col k=
      (productPolynomial L initial row col).coeff k := by
  have hm:=Nat.mul_le_mul_right L.order (show row+1 ≤ L.order by omega)
  have hEntry : row*L.order+col < cells L := by dsimp only [cells];nlinarith only [hm,hc]
  have hp:=hProduct (row*L.order+col) hEntry k (by omega)
  rw [NLAPolynomialMatrixCoefficientAlgebra.flatPolynomial_entry _ L.order row col hr hc] at hp
  rw [cropped_coefficient L productMemory croppedMemory hCrop row col k hr hc hk hKeep]
  exact hp

theorem coefficient_prefix (L : Layout) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z, z < L.arena → memory z=initial z)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (row col k : ℕ) (hr : row < L.rows) (hc : col < L.cols) (hk : k < L.keep) :
    NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep row col k=
      NLAPolynomialTileAccumulateState.coefficient initial L.output L.cols L.keep row col k := by
  have hm:=Nat.mul_le_mul_right L.cols (show row+1 ≤ L.rows by omega)
  have hCell : row*L.cols+col < L.rows*L.cols := by nlinarith only [hm,hc]
  have hm2:=Nat.mul_le_mul_right L.keep (show row*L.cols+col+1 ≤ L.rows*L.cols by omega)
  have hIndex : (row*L.cols+col)*L.keep+k < L.rows*(L.cols*L.keep) := by nlinarith only [hm2,hk]
  apply Complex.ext
  · exact hPrefix _ (by nlinarith only [hIndex,hBefore])
  · exact hPrefix _ (by nlinarith only [hIndex,hBefore])

end NLAPolynomialProductTileAlgebra
