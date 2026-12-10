module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedGridClockWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedLeafGridClock
open NLAThinProductBlocking NLABatchedCoreTwoProductData NLABatchedCoreStoppedData
open NLABatchedCoreStoppedTileMass NLABatchedCoreStoppedGridClock

def capacity (L : Layout) (g H shift vs ws : ℕ) : Layout :=
  NLABatchedCorePackedLeafData.leafCapacity (currentLayout L g H shift vs ws)

theorem capacity_chunks (L : Layout) (g H shift vs ws : ℕ) (hH : 0<H)
    (hm : g*H=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) :
    chunks (capacity L g H shift vs ws) ≤ g :=
  chunks_at_mass L g H shift vs ws hH hm hw

theorem first_factor (L : Layout) (g H shift vs ws : ℕ) (hg : 0<g) (hStop : ¬2*g<L.alpha) :
    (blockCount (firstLayout (capacity L g H shift vs ws)).rows g+1)*
      (blockCount (firstLayout (capacity L g H shift vs ws)).inner g+1) ≤ 6 := by
  change (blockCount L.alpha g+1)*(blockCount g g+1) ≤ 6
  have ha:=terminal_alpha_blocks L.alpha g hg hStop
  have hi:=blockCount_le_of_cover g g 1 hg (by omega)
  nlinarith

theorem second_factor (L : Layout) (g H shift vs ws : ℕ) (hg : 0<g) (hH : 0<H)
    (hm : g*H=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) (hStop : ¬2*g<L.alpha) :
    (blockCount (secondLayout (capacity L g H shift vs ws)).rows g+1)*
      (blockCount (secondLayout (capacity L g H shift vs ws)).inner g+1) ≤ 6 := by
  change (blockCount (chunks (capacity L g H shift vs ws)) g+1)*(blockCount L.alpha g+1) ≤ 6
  have hr:=blockCount_le_of_cover (chunks (capacity L g H shift vs ws)) g 1 hg
    (by simpa only [Nat.one_mul] using capacity_chunks L g H shift vs ws hH hm hw)
  have hi:=terminal_alpha_blocks L.alpha g hg hStop
  nlinarith

theorem first_clock (K q R : ℕ) (L : Layout) (g H shift vs ws : ℕ) (hg : 0<g) (hStop : ¬2*g<L.alpha) :
    NLAPolynomialTallSkinnyExecution.gridClock K q R (firstLayout (capacity L g H shift vs ws)) ≤
      6*squareBudget K q R g H := by
  have hc:=NLAPolynomialTallSkinnyClock.grid_clock_block_bound K q R
    (firstLayout (capacity L g H shift vs ws)) hg (show g ≤ g from le_rfl)
      (by change H ≤ 2*H+1;omega)
  change NLAPolynomialTallSkinnyExecution.gridClock K q R (firstLayout (capacity L g H shift vs ws)) ≤
    (blockCount (firstLayout (capacity L g H shift vs ws)).rows g+1)*
      (blockCount (firstLayout (capacity L g H shift vs ws)).inner g+1)*squareBudget K q R g H at hc
  exact hc.trans (Nat.mul_le_mul_right _ (first_factor L g H shift vs ws hg hStop))

theorem second_clock (K q R : ℕ) (L : Layout) (g H shift vs ws : ℕ) (hg : 0<g) (hH : 0<H)
    (hm : g*H=L.halfPrecision) (hw : L.weightCount ≤ L.halfPrecision) (hStop : ¬2*g<L.alpha) :
    NLAPolynomialTallSkinnyExecution.gridClock K q R (secondLayout (capacity L g H shift vs ws)) ≤
      6*squareBudget K q R g H := by
  have hc:=NLAPolynomialTallSkinnyClock.grid_clock_block_bound K q R
    (secondLayout (capacity L g H shift vs ws)) hg (show g ≤ g from le_rfl)
      (by change 2*H ≤ 2*H+1;omega)
  change NLAPolynomialTallSkinnyExecution.gridClock K q R (secondLayout (capacity L g H shift vs ws)) ≤
    (blockCount (secondLayout (capacity L g H shift vs ws)).rows g+1)*
      (blockCount (secondLayout (capacity L g H shift vs ws)).inner g+1)*squareBudget K q R g H at hc
  exact hc.trans (Nat.mul_le_mul_right _ (second_factor L g H shift vs ws hg hH hm hw hStop))

end NLABatchedCoreStoppedLeafGridClock
