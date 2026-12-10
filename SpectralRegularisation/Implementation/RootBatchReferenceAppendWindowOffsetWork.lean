module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectWindowOffsetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceCardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def windowIndexKept (k:ℕ):Prop:=k∉lookupIndexChanges ∧ k∉heapChanges ∧
  k∉[31,180012,181220,183048,190438,190436,190485,190486,190487,190488]
def windowRealKept (k:ℕ):Prop:=k∉lookupRealChanges ∧ k∉[190361,190363,190438,190486]
instance (k:ℕ):Decidable (windowIndexKept k):=by unfold windowIndexKept;infer_instance
instance (k:ℕ):Decidable (windowRealKept k):=by unfold windowRealKept;infer_instance
theorem append_window_offset {n:ℕ} (x:Fin n→ℂ) (h start K:ℕ) (I:GridKey) (o:Offset K)
    (a:MachineState) (pc:a.pc=0) (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a):
    ∃ t f l u,execute (appendWindowOffset K o) t a=some f ∧ Halted (appendWindowOffset K o) f ∧
      t≤16*Nat.clog 2 (n+1)+11*(u-l)+65 ∧ f.indices 31=a.indices 31+(u-l) ∧
      CellSlice x h (offsetCell K I o) l u (a.indices 31) f.memory ∧
      WindowReady x h start I f ∧
      (∀ z,z<a.indices 31 ∨ a.indices 31+(u-l)≤z → f.memory z=a.memory z) ∧
      (∀ k,windowIndexKept k → f.indices k=a.indices k) ∧ ∀ k,windowRealKept k → f.registers k=a.registers k:=by
  let B:=start+h*levelStorageWords n
  obtain ⟨t,b,pick,hb,tc,bm,heap,rows,count,key,bi,br⟩:=select_window_offset x h start K I o a pc ready
  let e:={b with pc:=0}
  have mem:e.memory=a.memory:=bm
  have base:e.indices 31=a.indices 31:=bi 31 (by decide)
  have sorted:NLAFastL1RecordMemory.ReadsRows e.memory (e.indices 114352) (sortedCells x h):=by
    change NLAFastL1RecordMemory.ReadsRows e.memory (b.indices 114352) _;rw [mem,rows];exact ready.stored.rows
  have live:e.indices 114352+3*n≤e.indices 31:=by
    change b.indices 114352+3*n≤e.indices 31;rw [rows,base]
    exact (stored_sorted_span B n a.memory).trans ready.room
  have tree:HeapKeys (Nat.clog 2 (n+1)) (e.indices 190362) (paddedCellKeys x h) e.memory:=by
    change HeapKeys _ (b.indices 190362) _ e.memory;rw [heap,mem];exact ready.stored.tree
  obtain ⟨t',f,l,u,run,hf,cost,front,slice,_,_,fm,fi,fr⟩:=collect_any_cell x h (offsetCell K I o) e rfl rad key count
    ((bi 190365 (by decide)).trans ready.leaves) sorted live tree
  have fi'(k:ℕ)(ok:windowIndexKept k):f.indices k=a.indices k:=(fi k ok.2.1 ok.2.2).trans (bi k ok.1)
  have fr'(k:ℕ)(ok:windowRealKept k):f.registers k=a.registers k:=(fr k ok.2).trans (br k ok.1)
  rw [base] at front slice fm
  have safe(z:ℕ)(cut:z<a.indices 31 ∨ a.indices 31+(u-l)≤z):f.memory z=a.memory z:=(fm z cut).trans (congrFun mem z)
  refine ⟨_,_,l,u,execute_sequence _ _ _ _ _ _ _ pick hb run,halted_sequence _ _ _ hf,by omega,front,slice,?_,safe,fi',fr'⟩
  refine ⟨(fi' _ (by decide)).trans ready.dimension,(fi' _ (by decide)).trans ready.level,
    (fi' _ (by decide)).trans ready.stride,(fi' _ (by decide)).trans ready.startAddr,(fi' _ (by decide)).trans ready.depth,
    (fi' _ (by decide)).trans ready.leaves,(fr' _ (by decide)).trans ready.radix,
    (fr' _ (by decide)).trans ready.cx,(fr' _ (by decide)).trans ready.cy,?_,?_⟩
  · exact ready.room.trans (by change a.indices 31≤f.indices 31;rw [front];omega)
  · apply ready.stored.transport
    intro z _ hi;exact safe z (Or.inl (lt_of_lt_of_le hi ready.room))
end NLARootBatch.MomentGeometry
end
