module

/- Attributed source port of BatchedCoreStoppedLeafCapacityWork; original pinned source SHA256 092e8e5c8e646d5919a9541f2351b466e1b6868dda53adf38d5d2b5b71c38ee3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedStageCapacityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLeafCapacity
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductExecution
open NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafBatchData
open NLAFFTClientBatchedCoreStoppedCapacity NLAFFTClientBatchedCoreStoppedStageCapacity
open NLABatchedCoreTwoProductWindowReference

theorem leaf_valid (L : Layout) (C : ℕ) (hC : 1≤C)
    (hoPos : 0<L.order) (hgOrder : L.channels≤L.order) (hhPos : 0<L.halfPrecision)
    (ha : L.alpha≤C) (hb : L.beta≤C) (hg : L.channels≤C) (ho : L.order≤C)
    (hh : L.halfPrecision≤C) (hm : L.weightCount≤C)
    (hWeights : sourceReadEnd (weightLayout L)≤L.buffer)
    (hSpace : L.buffer+64*C^3≤L.output)
    (hAccumulator : L.output+2*(L.beta*L.outputCount)≤L.arena) : RootValid (leafLayout L) := by
  let T:=capacityLayout (leafLayout L)
  have hChunks : chunks T≤C := (chunks_le_weightCount T hhPos).trans hm
  have hChunks0 : chunks L≤C := (chunks_le_weightCount L hhPos).trans hm
  have hBuffer:=packed_bufferEnd_le L C hC hChunks0 ha hg ho hb hh
  have hBefore : bufferEnd T≤L.output := by change bufferEnd T≤L.buffer+38*C^3 at hBuffer;omega
  obtain ⟨pW,pL,pR,pF,pS⟩:=buffer_points T
  have aW:=pW.trans hBuffer
  have aL:=pL.trans hBuffer
  have aR:=pR.trans hBuffer
  have aF:=pF.trans hBuffer
  have hArena : L.buffer+64*C^3≤L.arena := by omega
  have hFirst : MatrixArena (firstLayout T) := by
    apply matrix_arena_of_capacity (firstLayout T) L.buffer C hC
    · change L.alpha≤C
      exact ha
    · change L.channels≤C
      exact hg
    · change L.order≤C
      exact ho
    · change L.halfPrecision≤3*C
      omega
    · change L.halfPrecision≤3*C
      omega
    · change leftBase T≤L.buffer+38*C^3
      exact aL
    · change rightBase T≤L.buffer+38*C^3
      exact aR
    · exact aF
    · exact hArena
  have hSecond : MatrixArena (secondLayout T) := by
    apply matrix_arena_of_capacity (secondLayout T) L.buffer C hC
    · change chunks T≤C
      exact hChunks
    · change L.alpha≤C
      exact ha
    · change L.order≤C
      exact ho
    · change L.halfPrecision≤3*C
      omega
    · change 2*L.halfPrecision≤3*C
      omega
    · change weightBase T≤L.buffer+38*C^3
      exact aW
    · change firstBase T≤L.buffer+38*C^3
      exact aF
    · change secondBase T≤L.buffer+38*C^3
      exact pS.trans hBuffer
    · exact hArena
  refine ⟨hoPos,hgOrder,hhPos,?_,left_read_before_buffer L,right_read_before_buffer L,
    hFirst,hSecond,hBefore,hAccumulator⟩
  have he : sourceReadEnd (weightLayout (leafLayout L))=sourceReadEnd (weightLayout L) :=rfl
  rw [he]
  exact hWeights.trans (NLAFFTClientBatchedCorePackedLeafData.fresh_le_leafBuffer L)

end NLAFFTClientBatchedCoreStoppedLeafCapacity
