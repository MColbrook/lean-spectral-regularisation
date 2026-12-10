module

/- Attributed source port of BatchedCoreLeafBatchDataWork; original pinned source SHA256 c3368827f48fe69a166a79c8760dd5f27734f66bc88c9676684c808e51a5af2c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafSourceExecutionWork

@[expose] public section

/- One ordinary capacity layout suffices for all clipped RHS batches.
No per-batch validity or future execution is a caller input. -/
noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductExecution
open NLABatchedCoreTwoProductWindowReference

def batchCount (L : Layout) (start : ℕ) : ℕ := min L.order (L.beta-start)

def capacityLayout (L : Layout) : Layout := {L with beta:=L.order,mode:=1}

def batchLayout (L : Layout) (start count : ℕ) : Layout :=
  {L with
    beta:=count,mode:=1,
    right:=L.right+2*(start*L.channels*twicePrecision L),
    output:=L.output+2*(start*L.outputCount)}

structure RootValid (L : Layout) : Prop where
  order_pos : 0<L.order
  channels_le : L.channels≤L.order
  precision_pos : 0<L.halfPrecision
  weights_read : sourceReadEnd (weightLayout L)≤L.buffer
  left_read : sourceReadEnd (leftLayout L)≤L.buffer
  right_read : sourceReadEnd (rightLayout L)≤L.buffer
  first_arena : MatrixArena (firstLayout (capacityLayout L))
  second_arena : MatrixArena (secondLayout (capacityLayout L))
  buffers_before : bufferEnd (capacityLayout L)≤L.output
  accumulator_before_arena : L.output+2*(L.beta*L.outputCount)≤L.arena

theorem count_bounds (L : Layout) (start : ℕ) :
    batchCount L start≤L.order ∧ batchCount L start≤L.beta-start :=
  ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

theorem count_positive (L : Layout) (start : ℕ) (ho : 0<L.order) (hs : start<L.beta) :
    0<batchCount L start := lt_min ho (Nat.sub_pos_of_lt hs)

theorem count_cropped (L : Layout) (start : ℕ) (hs : start≤L.beta) :
    start+batchCount L start≤L.beta := by
  have h:=(count_bounds L start).2
  omega

theorem firstBase_le_capacity (L : Layout) (start count : ℕ) (hb : count≤L.order) :
    firstBase (batchLayout L start count)≤firstBase (capacityLayout L) := by
  dsimp only [firstBase,rightBase,leftBase,weightBase,chunks,twicePrecision,batchLayout,capacityLayout]
  gcongr

theorem secondBase_le_capacity (L : Layout) (start count : ℕ) (hb : count≤L.order) :
    secondBase (batchLayout L start count)≤secondBase (capacityLayout L) := by
  dsimp only [secondBase,firstBase,rightBase,leftBase,weightBase,chunks,twicePrecision,batchLayout,capacityLayout]
  gcongr

theorem bufferEnd_le_capacity (L : Layout) (start count : ℕ) (hb : count≤L.order) :
    bufferEnd (batchLayout L start count)≤bufferEnd (capacityLayout L) := by
  dsimp only [bufferEnd,secondBase,firstBase,rightBase,leftBase,weightBase,chunks,
    twicePrecision,triplePrecision,batchLayout,capacityLayout]
  gcongr

theorem first_arena (L : Layout) (start count : ℕ) (hb : count≤L.order)
    (v : MatrixArena (firstLayout (capacityLayout L))) :
    MatrixArena (firstLayout (batchLayout L start count)) := by
  constructor
  · simpa only [firstLayout,firstLeft,firstRows,firstInner,firstCols,firstKeep,
      capacityLayout,batchLayout,chunks,leftBase,weightBase,Nat.one_ne_zero,ite_false,
      NLAFFTClientPolynomialTallSkinnyData.leftStride] using v.left
  · apply le_trans ?_ v.right
    simp only [firstLayout,firstRight,firstRows,firstInner,firstCols,firstKeep,
      capacityLayout,batchLayout,chunks,rightBase,leftBase,weightBase,Nat.one_ne_zero,ite_false,
      NLAFFTClientPolynomialTallSkinnyData.rightStride]
    gcongr
  · apply le_trans ?_ v.output
    simp only [firstLayout,firstRows,firstInner,firstCols,firstKeep,
      capacityLayout,batchLayout,chunks,Nat.one_ne_zero,ite_false]
    gcongr
    exact firstBase_le_capacity L start count hb

theorem second_arena (L : Layout) (start count : ℕ) (hb : count≤L.order)
    (v : MatrixArena (secondLayout (capacityLayout L))) :
    MatrixArena (secondLayout (batchLayout L start count)) := by
  constructor
  · simpa only [secondLayout,secondLeft,secondInner,secondCount,secondKeep,
      capacityLayout,batchLayout,chunks,weightBase,Nat.one_ne_zero,ite_false,
      NLAFFTClientPolynomialTallSkinnyData.leftStride] using v.left
  · apply le_trans ?_ v.right
    simp only [secondLayout,secondRight,secondInner,secondCount,secondKeep,
      capacityLayout,batchLayout,chunks,Nat.one_ne_zero,ite_false,
      NLAFFTClientPolynomialTallSkinnyData.rightStride]
    gcongr
    exact firstBase_le_capacity L start count hb
  · apply le_trans ?_ v.output
    simp only [secondLayout,secondInner,secondCount,secondKeep,
      capacityLayout,batchLayout,chunks,twicePrecision,Nat.one_ne_zero,ite_false]
    gcongr
    exact secondBase_le_capacity L start count hb

theorem batch_valid (L : Layout) (start count : ℕ) (v : RootValid L)
    (hb : count≤L.order) (hs : start+count≤L.beta) :
    NLAFFTClientBatchedCoreTwoProductExecution.Valid (batchLayout L start count) := by
  refine ⟨v.order_pos,v.channels_le,hb,v.precision_pos,?_,?_,?_,
    first_arena L start count hb v.first_arena,second_arena L start count hb v.second_arena,?_⟩
  · simpa only [sourceReadEnd,weightLayout,batchLayout,chunks] using v.weights_read
  · simpa only [sourceReadEnd,leftLayout,batchLayout,twicePrecision] using v.left_read
  · have hm:=Nat.mul_le_mul_right (2*(L.channels*twicePrecision L)) hs
    have hr:=v.right_read
    dsimp only [sourceReadEnd,rightLayout,batchLayout,twicePrecision] at *
    nlinarith only [hm,hr]
  · have h:=(bufferEnd_le_capacity L start count hb).trans v.buffers_before
    exact h.trans (Nat.le_add_right _ _)

theorem batch_accumulator_before (L : Layout) (start count : ℕ) (v : RootValid L)
    (hs : start+count≤L.beta) :
    (batchLayout L start count).output+
      2*((batchLayout L start count).beta*(batchLayout L start count).outputCount)≤L.arena := by
  have hm:=Nat.mul_le_mul_right (2*L.outputCount) hs
  have ha:=v.accumulator_before_arena
  dsimp only [batchLayout]
  nlinarith only [hm,ha]

end NLAFFTClientBatchedCoreLeafBatchData
