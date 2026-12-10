module

public import SpectralRegularisation.Implementation.RootBatchReferenceQueryFromRowsFloorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBoundedPreparedSideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBoundedStaticWindowsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrepareOriginalSpatialSideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualStaticWindowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQueryFromSortedRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
open scoped BigOperators
theorem bounded_side_with_hierarchy_floor {n r l d p floor τ F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ)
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
    ∃t f start live,execute (prepareOriginalSpatialSide side) t a=some f ∧ Halted (prepareOriginalSpatialSide side) f ∧
      t≤staticSideBudget n k T (momentPackingBits n p) (∑i∈Finset.range k,rowPriceAt D side levels (d+i)) ∧
      StoredAtlasWindows p T floor dir (f.indices 31) x R f.memory ∧ QuerySource x T start live f ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      SpatialBankWords n d τ p f ∧
      (∀i∈staticCarry,f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧ a.indices 31≤f.indices 31 ∧
      (∀ i : ℕ, Nat.lt i (a.indices 31) → (Nat.lt i dir ∨ Nat.le (slotEnd dir (T+1) k) i) → f.memory i=a.memory i) ∧ f.indices 31≤a.indices 31+staticCacheAdded k (numeratorWidth side r l) T+queryAdded k (numeratorWidth side r l) T ∧ HierarchyFloor start (a.indices 31) f:=by
  intro k T dir x
  obtain ⟨u,g,run,hg,fee,windows,sv,nv,keep,grow,frame,cacheBound⟩:=bounded_original_static_windows D levels side R a pc words hd order src num
    prefixF prefixG rad bank before finish room count
  let g0:MachineState:={g with pc:=0}
  have src0:SourceView n levels D.X₀ D.W₀ D.eigenvals F g0:=sv.transport sv.live (fun _ _=>rfl) (fun _ _=>rfl)
  have num0:NumeratorInputs D G g0:=nv.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have first:dir≤a.indices 31:=(Nat.le_add_right _ _).trans (finish.trans room)
  obtain ⟨v,f,next,hf,bill,query,top,fixed,old,high⟩:=geometry_of_sorted_source_above D levels side g0 rfl
    ((keep _ (by decide)).1.trans words.dimension) ((keep _ (by decide)).1.trans words.cutoff) hd
    ((keep _ (by decide)).1.trans words.depth) src0 num0 (prefixG.trans (first.trans grow)) rad
  let out:=relocateState (carryStatic (cacheSortedSource side)).length f
  have up:g.indices 31≤out.indices 31:=by change g.indices 31≤f.indices 31;rw [top];dsimp only [g0];omega
  have grew:=grow.trans up
  have all(i:ℕ)(h:i∈staticCarry):out.indices i=a.indices i ∧ out.registers i=a.registers i:=
    ⟨((fixed i h).1).trans (keep i h).1,((fixed i h).2).trans (keep i h).2⟩
  have old':∀ i : ℕ, Nat.lt i (a.indices 31) → (Nat.lt i dir ∨ Nat.le (slotEnd dir (T+1) k) i) → out.memory i=a.memory i:=
    fun i hi away=>(old i (Nat.lt_of_lt_of_le hi grow)).trans (frame i hi away)
  have source:SourceView n levels D.X₀ D.W₀ D.eigenvals F out:=by
    apply src.transport (src.live.trans grew) (fun i hi=>old' i (hi.trans_le src.live) (Or.inl (hi.trans_le prefixF)))
    intro i h;apply (all i ?_).1
    simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at h ⊢;omega
  have data:NumeratorInputs D G out:=by
    apply num.transport (fun i hi=>old' i (hi.trans_le (prefixG.trans first)) (Or.inl (hi.trans_le prefixG)))
    intro i h;apply (all i ?_).1
    simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at h ⊢;omega
  have wf:SpatialBankWords n d τ p out:=
    ⟨(all _ (by decide)).1.trans words.dimension,(all _ (by decide)).1.trans words.cutoff,
      (all _ (by decide)).1.trans words.requested,(all _ (by decide)).1.trans words.threshold,
      (all _ (by decide)).1.trans words.depth,(all _ (by decide)).1.trans words.terms,
      (all _ (by decide)).1.trans words.width,(all _ (by decide)).1.trans words.bits,
      (all _ (by decide)).2.trans words.mesh,(all _ (by decide)).2.trans words.shift,(all _ (by decide)).2.trans words.radix⟩
  let begin:=g.indices 31+2*(k*numeratorWidth side r l)+2*k+k*pathSize T
  let stop:=begin+(T+1)*levelStorageWords k+(k+1)
  refine ⟨_,out,begin,stop,execute_sequence _ _ _ _ _ _ _ run hg next,halted_sequence _ _ _ hf,
    Nat.add_le_add (Nat.add_le_add_right fee 1) bill,?_,?_,source,data,wf,all,grew,old',?_,?_⟩
  · apply windows.copy up
    · intro i _ hi;exact old i (Nat.lt_of_lt_of_le hi windows.room)
    · intro i _ hi;exact old i hi
  · exact QuerySource.move (f:=out) query query.present (fun _ _=>rfl) (fun _ _=>rfl)
  · have fv:out.indices 31=g.indices 31+queryAdded k (numeratorWidth side r l) T:=by
      change f.indices 31=_;simpa only [g0,queryAdded,Nat.add_assoc] using top
    rw [fv];exact Nat.add_le_add_right cacheBound _
  · exact ⟨grow.trans high.levels,grow.trans high.paths,grow.trans high.ordinals⟩
end NLARootBatch.MomentGeometry
end
