module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedSlotReadWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedLeafCapacityWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedRootLeaf
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedData NLABatchedCoreStoppedRootStorage
open NLABatchedCoreStoppedSlotRead NLABatchedCoreStoppedLeafCapacity
open NLABatchedCoreTwoProductWindowReference NLABatchedCoreLeafRepackData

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
    NLABatchedCoreLeafBatchData.RootValid (leafLayout (currentLayout L g N shift vs ws)) := by
  obtain ⟨hC,ha,hb,hInitial,hmCount,hP⟩:=dimension_bounds L
  have hMass:=mass_bounds L g N hg hN hm
  have hRead : sourceReadEnd (weightLayout (currentLayout L g N shift vs ws))≤commonBuffer L :=
    (weight_read_before L v g N shift vs ws hN hMass.2).trans (buffer_before_common L)
  exact leaf_valid (currentLayout L g N shift vs ws) (dimensionCap L) hC hg le_rfl hN
    ha hb (hMass.1.trans hInitial) (hMass.1.trans hInitial) (hMass.2.trans hInitial) hmCount
    hRead v.temporary_before_output v.accumulator_before_arena

end NLABatchedCoreStoppedRootLeaf
