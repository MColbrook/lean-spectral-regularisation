module

/- Attributed source port of BatchedCoreStoppedRootLeafWork; original pinned source SHA256 865997e13d3ee20a3e83571e5e25b9ac7432b63f97870cf62db24dea049be424. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSlotReadWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLeafCapacityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedRootLeaf
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreStoppedSlotRead NLAFFTClientBatchedCoreStoppedLeafCapacity
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreLeafRepackData

theorem source_spans_from_root (L : Layout) (v : RootStorage L) (level g N vs ws : ℕ)
    (hm : g*N=L.halfPrecision) (hl : level+1≤L.halfPrecision+2)
    (hs : SourcePositions L level vs ws) :
    vs+2*(L.alpha*g*N)≤commonBuffer L ∧ ws+2*(L.beta*g*N)≤commonBuffer L := by
  rcases hs with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · obtain ⟨_,hV,hW⟩:=original_sources_before L v
    constructor
    · rw [show L.alpha*g*N=L.alpha*(g*N) by ring,hm]
      exact hV.trans (buffer_before_common L)
    · rw [show L.beta*g*N=L.beta*(g*N) by ring,hm]
      exact hW.trans (buffer_before_common L)
  · exact slot_bounds L level g N hm hl

theorem leaf_valid_from_root (L : Layout) (v : RootStorage L) (level g N shift vs ws : ℕ)
    (hg : 0<g) (hN : 0<N) (hm : g*N=L.halfPrecision) :
    NLAFFTClientBatchedCoreLeafBatchData.RootValid (leafLayout (currentLayout L g N shift vs ws)) := by
  obtain ⟨hC,ha,hb,hInitial,hmCount,hP⟩:=dimension_bounds L
  have hMass:=mass_bounds L g N hg hN hm
  have hRead : sourceReadEnd (weightLayout (currentLayout L g N shift vs ws))≤commonBuffer L :=
    (weight_read_before L v g N shift vs ws hN hMass.2).trans (buffer_before_common L)
  exact leaf_valid (currentLayout L g N shift vs ws) (dimensionCap L) hC hg le_rfl hN
    ha hb (hMass.1.trans hInitial) (hMass.1.trans hInitial) (hMass.2.trans hInitial) hmCount
    hRead v.temporary_before_output v.accumulator_before_arena

end NLAFFTClientBatchedCoreStoppedRootLeaf
