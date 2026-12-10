module

public import SpectralRegularisation.Implementation.RootBatchReferenceRelocatedSpatialBooksWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOppositeSpatialTransportWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStaticSideFloorAndFrontWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRecurrentSpatialBookWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualStaticWindowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQueryFromSortedRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
set_option maxHeartbeats 4200000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def saveOriginalSpatialSide(side:Bool):=sequenceProgram (prepareOriginalSpatialSide side) (program (persistentGeometryCopies side false))
theorem save_original_spatial_side {n r l d p floor τ F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ)
    (a:MachineState)(pc:a.pc=0)(words:SpatialBankWords n d τ p a)(hd:d≤n)(order:2≤n)
    (src:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)
    (prefixF:F≤a.indices (gramDirectoryPort side))(prefixG:G≤a.indices (gramDirectoryPort side))
    (rad:∀i,‖sortedLowPole D levels side d i‖≤2)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side))
    (finish:slotEnd (a.indices (gramDirectoryPort side)) (τ+14+1) (n-d)≤floor)(room:floor≤a.indices 31)(count:a.indices 190522=n-d):
    let k:=n-d
    let T:=τ+14
    let dir:=a.indices (gramDirectoryPort side)
    let x:=sortedLowPole D levels side d
    ∃t f,execute (saveOriginalSpatialSide side) t a=some f ∧ Halted (saveOriginalSpatialSide side) f ∧
      t≤staticSideBudget n k T (momentPackingBits n p) (∑i∈Finset.range k,rowPriceAt D side levels (d+i))+10 ∧
      ResidentSpatialSide side x p T floor dir R f ∧ SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      SpatialBankWords n d τ p f ∧ (∀i∈staticCarry,i∉(persistentGeometryCopies side false).map destination → f.indices i=a.indices i) ∧
      (∀i∈staticCarry,f.registers i=a.registers i) ∧ a.indices 31≤f.indices 31 ∧
      (∀ i : ℕ,Nat.lt i (a.indices 31) → (Nat.lt i dir ∨ Nat.le (slotEnd dir (T+1) k) i) → f.memory i=a.memory i) ∧
      f.indices 31≤a.indices 31+staticCacheAdded k (numeratorWidth side r l) T+queryAdded k (numeratorWidth side r l) T:=by
  intro k T dir x
  obtain ⟨u,g,start,live,run,hg,bill,w,q,srcg,numg,sw,keep,up,old,cap,high⟩:=
    bounded_side_with_hierarchy_floor D levels side R a pc words hd order src num prefixF prefixG rad bank before finish room count
  let g0:MachineState:={g with pc:=0}
  have qr:QuerySource x T start live g0:=q.move q.present (fun _ _=>rfl) (fun _ _=>rfl)
  have region:HierarchyFloor start floor g0:=⟨room.trans high.levels,room.trans high.paths,room.trans high.ordinals⟩
  let h:=NLANaturalIndexCode.run (persistentGeometryCopies side false) g0
  let out:=relocateState (prepareOriginalSpatialSide side).length h
  obtain ⟨next,hf,saved,active,mem,re,ix⟩:=save_hierarchy side g0 rfl qr region
  have same(i:ℕ)(hi:i<194000):out.indices i=g.indices i:=by
    exact ix i (save_below_geometry side hi)
  have front:out.indices 31=g.indices 31:=same 31 (by decide)
  have sg:SourceView n levels D.X₀ D.W₀ D.eigenvals F out:=by
    apply srcg.transport (srcg.live.trans front.ge) (fun i _=>congrFun mem i)
    intro i hi;apply same;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  have ng:NumeratorInputs D G out:=by
    apply NumeratorInputs.transport (g:=out) numg (fun i _=>congrFun mem i)
    intro i hi;apply same;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  have sf:SpatialBankWords n d τ p out:=
    ⟨(same _ (by decide)).trans sw.dimension,(same _ (by decide)).trans sw.cutoff,(same _ (by decide)).trans sw.requested,
      (same _ (by decide)).trans sw.threshold,(same _ (by decide)).trans sw.depth,(same _ (by decide)).trans sw.terms,
      (same _ (by decide)).trans sw.width,(same _ (by decide)).trans sw.bits,
      (congrFun re _).trans sw.mesh,(congrFun re _).trans sw.shift,(congrFun re _).trans sw.radix⟩
  have ss:SavedHierarchy side x T start live floor out:=saved.relocate (prepareOriginalSpatialSide side).length
  refine ⟨_,out,execute_sequence (prepareOriginalSpatialSide side) (program (persistentGeometryCopies side false)) a g h u 9 run hg next,halted_sequence (prepareOriginalSpatialSide side) (program (persistentGeometryCopies side false)) h hf,Nat.add_le_add_right bill 10,
    ⟨w.copy front.ge (fun i _ _=>congrFun mem i) (fun i _ _=>congrFun mem i),start,live,ss⟩,sg,ng,sf,
    ?_,?_,up.trans front.ge,fun i hi away=>(congrFun mem i).trans (old i hi away),front.le.trans cap⟩
  · intro i hi hz;exact (ix i hz).trans (keep i hi).1
  · intro i hi;exact (congrFun re i).trans (keep i hi).2
end NLARootBatch.MomentGeometry
end
