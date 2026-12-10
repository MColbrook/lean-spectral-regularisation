module

public import SpectralRegularisation.Implementation.PolynomialProductTileCallerWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTileRuntime
open NLAPolynomialProductTileData NLAPolynomialProductTileExecution

theorem productTileClock_bound (K q R : ℕ) (L : Layout) (hCols : L.cols ≤ L.order) :
    productTileClock K q R L ≤
      NLAPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
        400*(cells L*(L.keep+1)+L.order+1) := by
  have ht:=NLAPolynomialTileAccumulateRuntime.tileClock_bound (accumulateLayout L) hCols
  change NLAPolynomialTileAccumulateRuntime.tileClock (accumulateLayout L) ≤
    200*(cells L*(L.keep+1)+L.order+1) at ht
  dsimp only [productTileClock]
  nlinarith only [ht,Nat.zero_le (cells L*L.keep),Nat.zero_le (cells L),Nat.zero_le L.order]

end NLAPolynomialProductTileRuntime
