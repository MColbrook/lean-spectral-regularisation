module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalActiveMomentAtlasWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLiveTargetSlotWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceControlsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCacheInvariantWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSourceLevelsWithPathsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootGeneralCandidate NLARootBatch.Gather
  NLAResolventTrueVectors NLAFFTClientCauchyDenseCanonicalData
structure StoredAtlasWindows {n d:ℕ}(p T floor dir frozen:ℕ)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(mem:ℕ→ℝ):Prop where
  room:slotEnd dir (T+1) (n-d)≤frozen
  window:∀h,h≤T → ∀j:Fin (n-d),FirstCellRank x h j → Nonempty (PublishedWindow p floor
    (descriptorAddress dir (n-d) h j.val) frozen x h j R mem)
theorem StoredAtlasWindows.copy {n d p T floor dir frozen B:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{m f:ℕ→ℝ}
    (w:StoredAtlasWindows p T floor dir frozen x R m)(grow:frozen≤B)
    (desc : ∀ i : ℕ, Nat.le dir i → Nat.lt i (slotEnd dir (T+1) (n-d)) → f i = m i)
    (data : ∀ i : ℕ, Nat.le floor i → Nat.lt i frozen → f i = m i):StoredAtlasWindows p T floor dir B x R f:=by
  refine ⟨w.room.trans grow,?_⟩
  intro h hh j first;obtain ⟨v⟩:=w.window h hh j first
  refine v.transport grow (fun i hi=>desc _ ?_ ?_) data
  · exact (slot_starts (dir:=dir) (h:=h) (k:=n-d) (j:=j.val)).trans (Nat.le_add_right _ _)
  · exact (Nat.add_lt_add_left hi _).trans_le (slot_fits (dir:=dir) (Nat.lt_succ_of_le hh) j.isLt)
theorem QuerySource.tickets {k T start live:ℕ}{x:Fin k→ℂ}{a:MachineState}(src:QuerySource x T start live a):
    TicketSpatialSource x T start (a.indices 31) a:=
  ⟨src.dimension,src.maxDepth,src.stride,src.startAddr,src.depth,src.leaves,src.ordRoom.trans src.present,src.ordinals,
    src.pathRoom.trans src.present,src.paths,fun h le=>(src.levelRoom h le).trans src.present,src.stored⟩
theorem scene_of_current_low_words {n r l d k p T start floor s live:ℕ}{origin a:MachineState}
    (D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(levels:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ):
    let x:=fun i:Fin (n-d)=>sourcePole side D (sortedPermutation levels (lowSortedIndex d i))
    let U:=rawMatrix a.memory (a.indices (lowSlotBase side+1)) (n-d) k
    LowStoredAt D levels side d z pick k origin a →
    QuerySource x T start live a →
    StoredAtlasWindows p T floor (a.indices (gramDirectoryPort side)) (a.indices 31) x R a.memory →
    a.indices 190379=s →
    @OriginalFeatureScene n d p floor T start k s side x U R a ∧
      (∀c,(∑i,Complex.normSq (U i c))≤1):=by
  intro x U low geo windows depth
  obtain ⟨rank,_,ub,_,nb,_,nodes,_,_,col,_,_,_⟩:=low.read
  have port:savedLowRank side=lowSlotBase side:=by cases side <;>rfl
  refine ⟨⟨geo.maxDepth,geo.dimension,port.symm ▸ rank,depth,geo.stride,geo.startAddr,geo.depth,geo.leaves,port.symm ▸ nb,
    port.symm ▸ ub,port.symm ▸ nodes,?_,fun h hh=>(geo.levelRoom h hh).trans geo.present,geo.stored,
    fun h hh j=>(slot_fits (Nat.lt_succ_of_le hh) j.isLt).trans windows.room,windows.window⟩,fun c=>(col c).2⟩
  intro i j;rw [port];rfl
end NLARootBatch.MomentGeometry
end
