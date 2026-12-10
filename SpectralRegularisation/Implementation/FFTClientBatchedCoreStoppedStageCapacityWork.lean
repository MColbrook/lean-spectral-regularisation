module

/- Attributed source port of BatchedCoreStoppedStageCapacityWork; original pinned source SHA256 4bf62db8c69338d418918fb54be0c29cc2b72cf410033c8086c00d4772e22054. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCapacityWork

@[expose] public section

/-! Local kernel validity follows from explicit scalar dimension/address
bounds. No per-call trace, output polynomial or execution budget is supplied. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedStageCapacity
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductExecution
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCapacity
open NLABatchedCoreTwoProductWindowReference

theorem buffer_points (T : Layout) :
    weightBase T≤bufferEnd T ∧ leftBase T≤bufferEnd T ∧ rightBase T≤bufferEnd T ∧
      firstBase T≤bufferEnd T ∧ secondBase T≤bufferEnd T := by
  dsimp only [weightBase,leftBase,rightBase,firstBase,secondBase,bufferEnd]
  omega

theorem lower_valid (L : Layout) (g h shift vs ws C : ℕ)
    (hC : 1≤C) (hgPos : 0<g) (hhPos : 0<h)
    (ha : L.alpha≤C) (hb : L.beta≤C) (hg : g≤C) (hh : h≤C) (hm : L.weightCount≤C)
    (hRun : 2*g+1≤L.alpha)
    (hWeights : sourceReadEnd (weightLayout (lowerLayout L g h shift vs ws))≤commonBuffer L)
    (hLeft : sourceReadEnd (leftLayout (lowerLayout L g h shift vs ws))≤commonBuffer L)
    (hRight : sourceReadEnd (rightLayout (lowerLayout L g h shift vs ws))≤commonBuffer L)
    (hSpace : commonBuffer L+64*C^3≤L.output)
    (hAccumulator : L.output+2*(L.beta*L.outputCount)≤L.arena) :
    NLAFFTClientBatchedCoreSharedLowerExecution.Valid (lowerLayout L g h shift vs ws) := by
  let T:=lowerLayout L g h shift vs ws
  have hMode : T.mode=0 :=rfl
  have hChunks : chunks T≤C := (chunks_le_weightCount T hhPos).trans hm
  have hBuffer:=bufferEnd_le T C hChunks ha hg hb hh
  change bufferEnd T≤commonBuffer L+22*C^3 at hBuffer
  have hBefore : bufferEnd T≤L.output := by omega
  have h38 : bufferEnd T≤commonBuffer L+38*C^3 := by omega
  obtain ⟨pW,pL,pR,pF,pS⟩:=buffer_points T
  have aW:=pW.trans h38
  have aL:=pL.trans h38
  have aF:=pF.trans h38
  have aS:=pS.trans h38
  have hArena : commonBuffer L+64*C^3≤L.arena := by omega
  have hFirst : MatrixArena (firstLayout T) := by
    apply matrix_arena_of_capacity (firstLayout T) (commonBuffer L) C hC
    · change chunks T≤C
      exact hChunks
    · change L.alpha≤C
      exact ha
    · change g≤C
      exact hg
    · change h≤3*C
      omega
    · change 2*h≤3*C
      omega
    · change weightBase T≤commonBuffer L+38*C^3
      exact aW
    · change leftBase T≤commonBuffer L+38*C^3
      exact aL
    · exact aF
    · exact hArena
  have hTile : NLAFFTClientBatchedCoreRhsBatchData.tileBase T≤commonBuffer L+38*C^3 := by
    have hFirst22:=pF.trans hBuffer
    have ht1:=mul_three_le (chunks T) g h C hChunks hg hh
    have ht2:=mul_three_le L.beta 1 h C hb hC hh
    have ht3:=mul_three_le 1 1 h C hC hC hh
    change firstBase T+4*(chunks T*g+L.beta+1)*h≤commonBuffer L+38*C^3
    nlinarith only [hFirst22,ht1,ht2,ht3]
  have hProduct : MatrixArena (NLAFFTClientBatchedCoreRhsBatchData.productLayout T T.channels) := by
    apply matrix_arena_of_capacity (NLAFFTClientBatchedCoreRhsBatchData.productLayout T T.channels)
      (commonBuffer L) C hC
    · exact hChunks
    · exact hg
    · exact hg
    · change 2*h≤3*C
      omega
    · change 3*h≤3*C
      omega
    · exact aF
    · exact hTile
    · exact aS
    · exact hArena
  exact ⟨⟨hgPos,le_rfl,hhPos,hWeights,hLeft,hRight,hFirst⟩,
    ⟨hgPos,hgPos,le_rfl,hRun,hhPos,hBefore,hAccumulator,hProduct⟩⟩

end NLAFFTClientBatchedCoreStoppedStageCapacity
