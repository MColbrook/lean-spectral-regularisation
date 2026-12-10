module

/- Attributed source port of BatchedCoreLeafBatchLoopDataWork; original pinned source SHA256 22c09bfdc6d799690bbe09e7d8c7091d57ad4f9dcfad50a8397801a2d394d13d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchLoopData
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData

def batches (L : Layout) : ℕ := NLAThinProductBlocking.blockCount L.beta L.order
def batchStart (L : Layout) (done : ℕ) : ℕ := min L.beta (done*L.order)

theorem batchStart_zero (L : Layout) : batchStart L 0=0 := by simp [batchStart]

theorem batchStart_before (L : Layout) (done : ℕ) (ho : 0<L.order) (hd : done<batches L) :
    batchStart L done=done*L.order ∧ batchStart L done<L.beta := by
  have h:=NLANaturalTileCover.before_cover L.beta L.order done ho hd
  exact ⟨Nat.min_eq_right (Nat.le_of_lt h),by simpa only [batchStart,Nat.min_eq_right (Nat.le_of_lt h)] using h⟩

theorem batchStart_end (L : Layout) (ho : 0<L.order) : batchStart L (batches L)=L.beta :=
  Nat.min_eq_left (NLAThinProductBlocking.blockCount_cover L.beta L.order ho)

theorem batchStart_advance (L : Layout) (done : ℕ) :
    batchStart L done+batchCount L (batchStart L done)=batchStart L (done+1) := by
  dsimp only [batchStart,batchCount]
  rw [Nat.add_mul]
  omega

theorem scratchEnd_batch (K q R : ℕ) (L : Layout) (start count : ℕ) :
    NLAFFTClientBatchedCoreTwoProductFrame.scratchEnd K q R (batchLayout L start count)=
      NLAFFTClientBatchedCoreTwoProductFrame.scratchEnd K q R (capacityLayout L) := rfl

def roundBudget (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (capacityLayout L)+35

theorem batchClock_le (K q R : ℕ) (L : Layout) (start : ℕ) :
    NLAFFTClientBatchedCoreLeafBatchExecution.batchClock K q R L start+2≤roundBudget K q R L := by
  have hb:=(count_bounds L start).1
  dsimp only [NLAFFTClientBatchedCoreLeafBatchExecution.batchClock,roundBudget]
  suffices h : NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (batchLayout L start (batchCount L start))≤
      NLAFFTClientBatchedCoreTwoProductExecution.executionClock K q R (capacityLayout L) by omega
  dsimp only [NLAFFTClientBatchedCoreTwoProductExecution.executionClock,NLAFFTClientBatchedCoreTwoProductWindowCall.windowClock,
    weightLayout,leftLayout,rightLayout,firstLayout,secondLayout,joinLayout,
    firstRows,firstInner,firstCols,firstKeep,secondInner,secondCount,secondKeep,rightCount,
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock,NLAFFTClientPolynomialTallSkinnyData.outputCount,
    NLAFFTClientPolynomialTallSkinnyData.outputStride,NLAFFTClientPolynomialTallSkinnyBody.bodyClock,
    NLAFFTClientPolynomialTallSkinnyData.cells,NLABatchedPolynomialJoinExecution.joinClock,
    batchLayout,capacityLayout,chunks,twicePrecision,triplePrecision]
  simp only [Nat.one_ne_zero,ite_false]
  gcongr

def MemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z,(z<L.buffer ∨ bufferEnd (capacityLayout L)≤z) →
    (z<L.output ∨ L.output+2*(L.beta*L.outputCount)≤z) →
    (z<L.arena ∨ NLAFFTClientBatchedCoreTwoProductFrame.scratchEnd K q R (capacityLayout L)≤z) →
      memory z=initial z

theorem batch_frame (K q R : ℕ) (L : Layout) (start : ℕ) (hs : start≤L.beta)
    (initial memory : ℕ → ℝ)
    (h : NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R
      (batchLayout L start (batchCount L start)) initial memory) :
    MemoryFrame K q R L initial memory := by
  intro z hzB hzO hzA
  apply h z
  · rcases hzB with hz|hz
    · exact Or.inl hz
    · exact Or.inr ((bufferEnd_le_capacity L start (batchCount L start) (count_bounds L start).1).trans hz)
  · rcases hzO with hz|hz
    · exact Or.inl (lt_of_lt_of_le hz (Nat.le_add_right _ _))
    · right
      have hc:=count_cropped L start hs
      have hm:=Nat.mul_le_mul_right (2*L.outputCount) hc
      dsimp only [NLABatchedPolynomialJoinData.outputEnd,NLABatchedPolynomialJoinData.outputWords,
        NLABatchedPolynomialJoinData.outputCoefficients,joinLayout,batchLayout]
      nlinarith only [hm,hz]
  · rcases hzA with hz|hz
    · exact Or.inl hz
    · exact Or.inr ((scratchEnd_batch K q R L start (batchCount L start)).symm ▸ hz)

end NLAFFTClientBatchedCoreLeafBatchLoopData
