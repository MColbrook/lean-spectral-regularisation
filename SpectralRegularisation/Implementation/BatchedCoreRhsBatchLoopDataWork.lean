module

public import SpectralRegularisation.Implementation.BatchedCoreRhsBatchExecutionWork
public import SpectralRegularisation.Implementation.BatchedCoreRhsBatchLoopCodeWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreRhsBatchLoopData
open NLABatchedCoreTwoProductData NLABatchedCoreRhsBatchData

def batches (L : Layout) : ℕ := NLAThinProductBlocking.blockCount L.beta L.channels
def batchStart (L : Layout) (done : ℕ) : ℕ := min L.beta (done*L.channels)

theorem batchStart_zero (L : Layout) : batchStart L 0=0 := by simp [batchStart]
theorem batchStart_before (L : Layout) (done : ℕ) (hg : 0<L.channels) (hd : done<batches L) :
    batchStart L done=done*L.channels ∧ batchStart L done<L.beta := by
  have h:=NLANaturalTileCover.before_cover L.beta L.channels done hg hd
  exact ⟨Nat.min_eq_right (Nat.le_of_lt h),by simpa only [batchStart,Nat.min_eq_right (Nat.le_of_lt h)] using h⟩
theorem batchStart_end (L : Layout) (hg : 0<L.channels) : batchStart L (batches L)=L.beta := by
  exact Nat.min_eq_left (NLAThinProductBlocking.blockCount_cover L.beta L.channels hg)
theorem batchStart_advance (L : Layout) (done : ℕ) :
    batchStart L done+batchCount L (batchStart L done)=batchStart L (done+1) := by
  dsimp only [batchStart,batchCount]
  rw [Nat.add_mul]
  omega

structure Valid (L : Layout) : Prop where
  order_pos : 0<L.order
  channels_pos : 0<L.channels
  channels_le : L.channels ≤ L.order
  alpha_lower : 2*L.channels+1 ≤ L.alpha
  precision_pos : 0<L.halfPrecision
  buffers_before : bufferEnd L ≤ L.output
  accumulator_before_arena : L.output+2*(L.beta*L.outputCount) ≤ L.arena
  matrix_arena : NLABatchedCoreTwoProductExecution.MatrixArena (productLayout L L.channels)

theorem valid_at (L : Layout) (v : Valid L) (start : ℕ) (hs : start<L.beta) :
    NLABatchedCoreRhsBatchExecution.Valid L start := by
  have hb:=(count_bounds L start).1
  refine ⟨v.order_pos,v.channels_pos,v.channels_le,by omega,v.alpha_lower,v.precision_pos,hs,
    v.buffers_before,v.accumulator_before_arena,?_⟩
  constructor
  · exact v.matrix_arena.left
  · have h:=v.matrix_arena.right
    have hm:=Nat.mul_le_mul_left (2*(L.channels+1)*twicePrecision L) hb
    dsimp only [productLayout,NLAPolynomialTallSkinnyData.rightStride] at *
    nlinarith only [h,hm]
  · have h:=v.matrix_arena.output
    have hm:=Nat.mul_le_mul_left (2*(chunks L+1)*triplePrecision L) hb
    dsimp only [productLayout] at *
    nlinarith only [h,hm]

theorem arenaEnd_count (K q R : ℕ) (L : Layout) (count : ℕ) :
    NLAPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L count)=
      NLAPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L L.channels) := rfl

def roundBudget (K q R : ℕ) (L : Layout) : ℕ :=
  NLABatchedCoreTwoProductWindowCall.windowClock (gatherLayout L 0 L.channels)+
    NLAPolynomialTallSkinnyExecution.gridClock K q R (productLayout L L.channels)+
    NLABatchedPolynomialJoinExecution.joinClock (NLABatchedCoreRhsBatchData.joinLayout L 0 L.channels)+64

theorem batchClock_le (K q R : ℕ) (L : Layout) (start : ℕ) :
    NLABatchedCoreRhsBatchExecution.batchClock K q R L start+2 ≤ roundBudget K q R L := by
  have hb:=(count_bounds L start).1
  have hw:=Nat.mul_le_mul_left (L.channels*(40*L.halfPrecision+41)) hb
  have hp:=Nat.mul_le_mul_left (8*chunks L*triplePrecision L) hb
  have hj:=Nat.mul_le_mul_left (chunks L*(22*triplePrecision L+15)) hb
  dsimp only [NLABatchedCoreRhsBatchExecution.batchClock,roundBudget,
    NLABatchedCoreTwoProductWindowCall.windowClock,gatherLayout,
    NLAPolynomialTallSkinnyExecution.gridClock,NLAPolynomialTallSkinnyData.outputCount,
    NLAPolynomialTallSkinnyData.outputStride,NLAPolynomialTallSkinnyBody.bodyClock,
    NLAPolynomialTallSkinnyData.cells,productLayout,
    NLABatchedPolynomialJoinExecution.joinClock,NLABatchedCoreRhsBatchData.joinLayout,
    twicePrecision,triplePrecision] at *
  nlinarith only [hw,hp,hj]

end NLABatchedCoreRhsBatchLoopData
