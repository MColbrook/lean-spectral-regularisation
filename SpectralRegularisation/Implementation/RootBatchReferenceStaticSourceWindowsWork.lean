module

public import SpectralRegularisation.Implementation.RootBatchReferenceStaticCacheGrowthWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualSourceSceneWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentCacheSortedSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLivePolePanelWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStaticCacheFromPolesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLARootBatch.Packed
open scoped BigOperators
/- Same machine trace as cache_sorted_source. Retain the growing frontier and bounded region of every physical cell. -/
theorem static_windows_from_original_rows {n r l d p floor T F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(hd:d≤n)(depth:a.indices 190302=T)
    (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)(room:G≤a.indices 31)
    (norm:∀i,‖sortedLowPole D levels side d i‖≤2)(order:2≤n)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side))
    (finish:slotEnd (a.indices (gramDirectoryPort side)) (T+1) (n-d)≤floor)(floorLive:floor≤a.indices 31)
    (width:a.indices 187462=n-d)(bits:a.indices 187463=momentPackingBits n p)
    (H:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(P:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (scanWidth:a.indices 190522=n-d):
    let k:=n-d
    let B:=a.indices 31+2*(k*numeratorWidth side r l)+2*k+k*pathSize T
    let dir:=a.indices (gramDirectoryPort side)
    let x:=sortedLowPole D levels side d
    ∃t f,execute (cacheSortedSource side) t a=some f ∧ Halted (cacheSortedSource side) f ∧
      t≤(23+∑j∈Finset.range k,rowPriceAt D side levels (d+j))+1+
        (pathLevelClock k T+4*Nat.clog 2 (k+1)+27+(T+1)*(spatialLevelTime k (momentPackingBits n p)+9)) ∧
      f.indices 31≤B+(T+1)*levelStorageWords k+(T+1)*(3*(k*k)+19686*k) ∧
      (∀h,h≤T → ∀j:Fin k,FirstCellRank x h j → Nonempty (PublishedWindow p floor (descriptorAddress dir k h j.val) (f.indices 31) x h j R f.memory)) ∧
      (∀h,h≤T → StoredSpatialLevel x h (B+h*levelStorageWords k) f.memory) ∧
      (∀z,z<a.indices 31 → z<dir ∨ slotEnd dir (T+1) k≤z → f.memory z=a.memory z) ∧ a.indices 31≤f.indices 31 ∧
      NLARootBatch.MomentGeometry.StoredAtlasWindows p T floor dir (f.indices 31) x R f.memory:=by
  intro k B dir x
  obtain ⟨u,g,go,hg,price,physicalPtr,_,top,genuine,_,_,old,ix,re⟩:=gather_live_pole_panel D levels side a pc dim cut hd view num room
  let g0:MachineState:={g with pc:=0}
  have keep(i:ℕ)(hi:i∈spatialSourcePorts):g0.indices i=a.indices i:=by
    have no:∀i∈spatialSourcePorts,i≠savedPolePort side:=by cases side <;>decide +kernel
    exact ix _ (List.mem_append_left _ hi) (no i hi)
  have grow:a.indices 31≤g0.indices 31:=by change a.indices 31≤g.indices 31;rw [top];omega
  have dirEq:g0.indices (gramDirectoryPort side)=dir:=by cases side <;>exact keep _ (by decide)
  have grid:g0.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact keep _ (by decide)
  have bank':IntegerGramBank n d p R (g0.indices (mantissaPort side)) g0:=by rw [grid];exact bank.copy grow old
  have loc:g0.indices 181231=g.indices (savedPolePort side):=physicalPtr
  obtain ⟨v,f,code,hf,cost,cap,res,tree,ram,up⟩:=build_static_cache_grows side x R g0 rfl
    ((keep _ (by decide)).trans dim) ((keep _ (by decide)).trans cut) ((keep _ (by decide)).trans depth)
    (loc.symm ▸ genuine.live) (by intro i;rw [loc];exact genuine.read i) norm order bank'
    (by rw [dirEq,grid];exact before) (dirEq.symm ▸ finish) (floorLive.trans grow) ((keep _ (by decide)).trans width)
    ((keep _ (by decide)).trans bits) ((re _ (by decide)).trans H) ((re _ (by decide)).trans P) ((keep _ (by decide)).trans scanWidth)
  have origin:g0.indices 31+k*pathSize T=B:=congrArg (·+k*pathSize T) top
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg code,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,grow.trans up,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_right price 1) cost
  · rw [←origin];exact cap
  · intro h hl j first;rw [←dirEq];exact res h hl j first
  · intro h hl;rw [←origin];exact tree h hl
  · intro z lo outside;exact (ram z (lo.trans_le grow) (dirEq.symm ▸ outside)).trans (old z lo)
  · refine ⟨finish.trans (floorLive.trans (grow.trans up)),?_⟩
    intro h hl j first;rw [←dirEq];exact res h hl j first
end NLARootBatch.MomentConstruction
end
