module

/- Attributed source port of PolynomialProductTileRuntimeWork; original pinned source SHA256 c317757a2541f5571e46cb9b8a5caaa79fdaed2ef93ce1d797aea37300591685. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileRuntime
open NLAFFTClientPolynomialProductTileData NLAFFTClientPolynomialProductTileExecution

theorem productTileClock_bound (K q R : ℕ) (L : Layout) (hCols : L.cols ≤ L.order) :
    productTileClock K q R L ≤
      NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
        400*(cells L*(L.keep+1)+L.order+1) := by
  have ht:=NLAPolynomialTileAccumulateRuntime.tileClock_bound (accumulateLayout L) hCols
  change NLAPolynomialTileAccumulateRuntime.tileClock (accumulateLayout L) ≤
    200*(cells L*(L.keep+1)+L.order+1) at ht
  dsimp only [productTileClock]
  nlinarith only [ht,Nat.zero_le (cells L*L.keep),Nat.zero_le (cells L),Nat.zero_le L.order]

end NLAFFTClientPolynomialProductTileRuntime
