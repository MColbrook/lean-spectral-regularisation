module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedLinearClockWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedGridClockWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedStepClock
open NLAThinProductBlocking NLABatchedCoreTwoProductData NLABatchedCoreStoppedData
open NLABatchedCoreStoppedLinearClock NLABatchedCoreStoppedGridClock

theorem rhs_overhead_bound (alpha beta g h : ℕ) (hg : 0<g) (hh : 0<h) (ha : g ≤ alpha) :
    blockCount beta g*(1000*g*g*h+400) ≤ 1400*(g*h)*(alpha+beta) := by
  have hBase : 1 ≤ g*g*h := Nat.mul_pos (Nat.mul_pos hg hg) hh
  have hCover:=blockCount_width_lt beta g hg
  calc
    _ ≤ blockCount beta g*(1400*g*g*h) := by
      apply Nat.mul_le_mul_left
      nlinarith only [hBase]
    _ = 1400*(g*h)*(blockCount beta g*g) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem iteration_clock_bound (K q R : ℕ) (L : Layout) (g h shift vs ws : ℕ)
    (hg : 0<g) (hh : 0<h) (hm : g*(2*h)=L.halfPrecision)
    (hw : L.weightCount ≤ L.halfPrecision) (hRun : 2*g<L.alpha) :
    NLABatchedCoreSharedLowerExecution.sharedClock K q R (lowerLayout L g h shift vs ws)+
        NLABatchedCoreStoppedCrossCall.crossClock L g h+3*h+28 ≤
      3*(blockCount L.alpha g+1)*squareBudget K q R g h+
        6*blockCount L.beta g*squareBudget K q R g (2*h)+
          4000*(g*h)*(L.alpha+L.beta+1)+1000 := by
  have hp:=lower_prefix_linear K q R L g h shift vs ws hg hh hm hw
  have hr:=lower_round_linear K q R L g h shift vs ws hg hh hm hw
  have hFirst:=lower_first_grid_clock K q R L g h shift vs ws hg hh hm hw
  have hSecond:=lower_rhs_grid_clock K q R L g h shift vs ws hg hh hm hw
  have hCross:=cross_linear L g h hh
  have hCap : NLABatchedCoreRhsBatchLoopData.roundBudget K q R (lowerLayout L g h shift vs ws) ≤
      6*squareBudget K q R g (2*h)+(1000*g*g*h+400) := by nlinarith only [hr,hSecond]
  have hBatch:=Nat.mul_le_mul_left (blockCount L.beta g) hCap
  have hOver:=rhs_overhead_bound L.alpha L.beta g h hg hh (by omega)
  have hPrefix : NLABatchedCoreFirstKernelPrefix.prefixClock K q R (lowerLayout L g h shift vs ws) ≤
      3*(blockCount L.alpha g+1)*squareBudget K q R g h+
        400*(g*h)*(L.alpha+L.beta+1)+400 := by nlinarith only [hp,hFirst]
  have hRound : blockCount L.beta g*NLABatchedCoreRhsBatchLoopData.roundBudget K q R (lowerLayout L g h shift vs ws) ≤
      6*blockCount L.beta g*squareBudget K q R g (2*h)+1400*(g*h)*(L.alpha+L.beta) := by
    calc
      _ ≤ blockCount L.beta g*(6*squareBudget K q R g (2*h)+(1000*g*g*h+400)) := hBatch
      _ = 6*blockCount L.beta g*squareBudget K q R g (2*h)+
          blockCount L.beta g*(1000*g*g*h+400) := by ring
      _ ≤ _ := Nat.add_le_add_left hOver _
  have hgh : h ≤ g*h := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (show 1 ≤ g by omega)
  change NLABatchedCoreFirstKernelPrefix.prefixClock K q R (lowerLayout L g h shift vs ws)+
    blockCount L.beta g*NLABatchedCoreRhsBatchLoopData.roundBudget K q R (lowerLayout L g h shift vs ws)+5+
      NLABatchedCoreStoppedCrossCall.crossClock L g h+3*h+28 ≤ _
  nlinarith only [hPrefix,hRound,hCross,hgh,Nat.zero_le (g*h*L.alpha),
    Nat.zero_le (g*h*L.beta),Nat.zero_le (g*h)]

end NLABatchedCoreStoppedStepClock
