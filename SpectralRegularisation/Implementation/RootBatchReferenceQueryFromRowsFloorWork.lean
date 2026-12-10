module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentHierarchyFloorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQueryFromSortedRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCarryStaticSpatialWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLivePolePanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
open scoped BigOperators
theorem geometry_of_sorted_source_above {n r l d F G T:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(hd:d≤n)(depth:a.indices 190302=T)
    (v:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)(room:G≤a.indices 31)
    (rad:∀i,‖sortedLowPole D levels side d i‖≤2):
    let k:=n-d
    let qbase:=a.indices 31+2*(k*numeratorWidth side r l)+2*k+k*pathSize T
    let live:=qbase+(T+1)*levelStorageWords k+(k+1)
    ∃t f,execute (carryStatic (geometryOfSortedSource side)) t a=some f ∧ Halted (carryStatic (geometryOfSortedSource side)) f ∧
      t≤(23+∑i∈Finset.range k,rowPriceAt D side levels (d+i))+1+(pathLevelClock k T+4*Nat.clog 2 (k+1)+6*(k+1)+38)+7*staticCarry.length ∧
      QuerySource (sortedLowPole D levels side d) T qbase live f ∧ f.indices 31=live ∧
      (∀i∈staticCarry,f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
      (∀z,z<a.indices 31 → f.memory z=a.memory z) ∧ HierarchyFloor qbase (a.indices 31) f:=by
  intro k qbase live
  obtain ⟨u,g,first,hg,p1,ptr,_,top,nodes,_,_,old,ix,_⟩:=gather_live_pole_panel D levels side a pc dim cut hd v num room
  let g0:MachineState:={g with pc:=0}
  have keep(i:ℕ)(mem:i∈spatialSourcePorts):g0.indices i=a.indices i:=by
    have dis:∀j∈spatialSourcePorts,j≠savedPolePort side:=by cases side <;>decide +kernel
    exact ix _ (List.mem_append_left _ mem) (dis _ mem)
  have gr:a.indices 31≤g.indices 31:=by rw [top];omega
  obtain ⟨w,h,next,hn,p2,stop,geo,mem,high⟩:=current_query_geometry_above (sortedLowPole D levels side d) g0 rfl
    ((keep _ (by decide)).trans dim) ((keep _ (by decide)).trans cut) ((keep _ (by decide)).trans depth)
    (ptr.symm ▸ nodes.live) (fun i=>ptr.symm ▸ nodes.read i) rad
  let b:=relocateState (gatherPolePanel side).length h
  have bbase:g0.indices 31+k*pathSize T=qbase:=congrArg (·+k*pathSize T) top
  have endAt:b.indices 31=live:=by change h.indices 31=_;rw [stop,bbase]
  have src:QuerySource (sortedLowPole D levels side d) T qbase live h:=by
    dsimp only [live];rw [←bbase];exact geo
  have run:execute (geometryOfSortedSource side) (u+1+w) a=some b:=execute_sequence _ _ _ _ _ _ _ first hg next
  obtain ⟨f,guard,hf,eq,kp,untouched,front⟩:=carry_static pc run (halted_sequence _ _ _ hn)
  have out:QuerySource (sortedLowPole D levels side d) T qbase live f:=by
    apply src.move ((front.trans endAt).symm.le) (fun y _=>congrFun eq y)
    intro i hi
    by_cases e:i=190302
    · subst i;exact ((kp _ (by decide)).1.trans depth).trans src.maxDepth.symm
    · apply untouched
      · simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
      · simp only [sourceGeometryPorts,staticCarry,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  refine ⟨_,f,guard,hf,?_,out,front.trans endAt,kp,?_,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right p1 1) p2) _
  · intro z lo;exact (congrFun eq z).trans ((mem z (lo.trans_le gr)).trans (old z lo))
  · refine ⟨gr.trans (bbase ▸ high.levels),?_,?_⟩
    · rw [untouched 190340 (by decide) (by decide)];exact gr.trans high.paths
    · rw [untouched 190544 (by decide) (by decide)];exact gr.trans high.ordinals
end NLARootBatch.MomentGeometry
end
