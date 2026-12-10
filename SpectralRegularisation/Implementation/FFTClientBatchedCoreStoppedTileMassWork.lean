module

/- Attributed source port of BatchedCoreStoppedTileMassWork; original pinned source SHA256 4d55329248f37f66157864a5601e649047d20ca195a574a5ab830dbd6e317cf0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootStorageWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyClockWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientCallerWork

@[expose] public section

/-! Actual grid dimensions along the stopped schedule. These integer bounds
are used with the already checked separated polynomial-matrix clock; no cost
oracle or matrix execution is asserted by the geometry alone. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedTileMass
open NLAThinProductBlocking NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData

theorem blockCount_le_of_cover (n w c : ℕ) (hw : 0<w) (hc : n ≤ c*w) : blockCount n w ≤ c := by
  have hb:=blockCount_width_lt n w hw
  by_contra h
  have hm:=Nat.mul_le_mul_right w (show c+1 ≤ blockCount n w by omega)
  nlinarith only [hb,hc,hm]

theorem chunks_at_mass (L : Layout) (g H shift vs ws : ℕ) (hH : 0<H)
    (hm : g*H=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    chunks (currentLayout L g H shift vs ws) ≤ g := by
  apply blockCount_le_of_cover L.weightCount H g hH
  omega

theorem lower_chunks (L : Layout) (g h shift vs ws : ℕ) (hh : 0<h)
    (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    chunks (lowerLayout L g h shift vs ws) ≤ 2*g := by
  apply blockCount_le_of_cover L.weightCount h (2*g) hh
  nlinarith only [hm,hw]

theorem lower_row_blocks (L : Layout) (g h shift vs ws : ℕ) (hg : 0<g) (hh : 0<h)
    (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    blockCount (chunks (lowerLayout L g h shift vs ws)) g ≤ 2 :=
  blockCount_le_of_cover _ g 2 hg (lower_chunks L g h shift vs ws hh hm hw)

theorem lower_first_grid_factor (L : Layout) (g h shift vs ws : ℕ) (hg : 0<g) (hh : 0<h)
    (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    (blockCount (firstLayout (lowerLayout L g h shift vs ws)).rows g+1)*
      (blockCount (firstLayout (lowerLayout L g h shift vs ws)).inner g+1) ≤
        3*(blockCount L.alpha g+1) := by
  change (blockCount (chunks (lowerLayout L g h shift vs ws)) g+1)*(blockCount L.alpha g+1) ≤ _
  exact Nat.mul_le_mul_right _ (by have hb:=lower_row_blocks L g h shift vs ws hg hh hm hw;omega)

theorem lower_rhs_grid_factor (L : Layout) (g h shift vs ws : ℕ) (hg : 0<g) (hh : 0<h)
    (hm : g*(2*h)=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    (blockCount (NLAFFTClientBatchedCoreRhsBatchData.productLayout (lowerLayout L g h shift vs ws) g).rows g+1)*
      (blockCount (NLAFFTClientBatchedCoreRhsBatchData.productLayout (lowerLayout L g h shift vs ws) g).inner g+1) ≤ 6 := by
  change (blockCount (chunks (lowerLayout L g h shift vs ws)) g+1)*(blockCount g g+1) ≤ 6
  have hRows:=lower_row_blocks L g h shift vs ws hg hh hm hw
  have hInner:=blockCount_le_of_cover g g 1 hg (by omega)
  nlinarith

theorem terminal_alpha_blocks (alpha g : ℕ) (hg : 0<g) (hs : ¬2*g<alpha) :
    blockCount alpha g ≤ 2 := blockCount_le_of_cover alpha g 2 hg (by omega)

theorem rhs_batch_mass (beta g : ℕ) (hg : 0<g) :
    (blockCount beta g+1)*g ≤ beta+2*g := by
  have h:=blockCount_width_lt beta g hg
  nlinarith only [h]

theorem next_channel_cap (alpha g : ℕ) (hr : 2*g<alpha) : 2*g ≤ max 1 alpha := by omega

theorem initial_channel_cap (alpha : ℕ) : 1 ≤ max 1 alpha := Nat.le_max_left _ _

end NLAFFTClientBatchedCoreStoppedTileMass
