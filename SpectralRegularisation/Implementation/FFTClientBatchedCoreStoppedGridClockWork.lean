module

/- Attributed source port of BatchedCoreStoppedGridClockWork; original pinned source SHA256 6169b8e42dc29ba4c76e4880036d7263c45ab360f5ca8a39cd0b76448e58cc72. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedTileMassWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedGridClock
open NLAThinProductBlocking NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData
open NLAFFTClientBatchedCoreStoppedTileMass

def squareBudget (K q R g h : ℕ) : ℕ :=
  NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R g h+
    4000*(g*g*(h+2)+g+1)

theorem lower_first_grid_clock (K q R : ℕ) (L : Layout) (g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout (lowerLayout L g h shift vs ws)) ≤
      3*(blockCount L.alpha g+1)*squareBudget K q R g h := by
  let T:=firstLayout (lowerLayout L g h shift vs ws)
  have hc:=NLAFFTClientPolynomialTallSkinnyClock.grid_clock_block_bound K q R T hg
    (show T.cols ≤ T.order from le_rfl) (by change 2*h ≤ 2*h+1;omega)
  have hf:=lower_first_grid_factor L g h shift vs ws hg hh hm hw
  change NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R T ≤
    (blockCount T.rows g+1)*(blockCount T.inner g+1)*squareBudget K q R g h at hc
  exact hc.trans (Nat.mul_le_mul_right _ hf)

theorem lower_rhs_grid_clock (K q R : ℕ) (L : Layout) (g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R
        (NLAFFTClientBatchedCoreRhsBatchData.productLayout (lowerLayout L g h shift vs ws) g) ≤
      6*squareBudget K q R g (2*h) := by
  let T:=NLAFFTClientBatchedCoreRhsBatchData.productLayout (lowerLayout L g h shift vs ws) g
  have hc:=NLAFFTClientPolynomialTallSkinnyClock.grid_clock_block_bound K q R T hg
    (show T.cols ≤ T.order from le_rfl) (by change 3*h ≤ 2*(2*h)+1;omega)
  have hf:=lower_rhs_grid_factor L g h shift vs ws hg hh hm hw
  change NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R T ≤
    (blockCount T.rows g+1)*(blockCount T.inner g+1)*squareBudget K q R g (2*h) at hc
  exact hc.trans (Nat.mul_le_mul_right _ hf)

theorem square_linear_work_bound (g h : ℕ) (hg : 0<g) (hh : 0<h) :
    g*g*(h+2)+g+1 ≤ 5*(g*g*h) := by
  have h1:=Nat.mul_le_mul_left (g*g) (show 1 ≤ h by omega)
  have h2:=Nat.mul_le_mul_left g (show 1 ≤ g by omega)
  have h3 : 1 ≤ g*g := Nat.mul_pos hg hg
  nlinarith only [h1,h2,h3]

theorem squareBudget_bound (K q R g h : ℕ) (hg : 0<g) (hh : 0<h) :
    squareBudget K q R g h ≤
      NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R g h+20000*g*g*h := by
  have hb:=Nat.mul_le_mul_left 4000 (square_linear_work_bound g h hg hh)
  dsimp only [squareBudget]
  nlinarith only [hb]

end NLAFFTClientBatchedCoreStoppedGridClock
