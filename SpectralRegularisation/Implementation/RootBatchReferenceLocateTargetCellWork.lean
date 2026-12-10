module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectWindowOffsetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory

def locateOffset (K:ℕ) (o:Offset K):Program:=sequenceProgram (selectWindowOffset K o) findCellRange
structure LocatedRange {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (l u:ℕ):Prop where
  ordered:l≤u
  cap:u≤n
  exactly:∀ j:Fin n,(l≤j.val ∧ j.val<u) ↔ sourceKey (cellWidth h) (x (spatialPermutation x h j))=I
theorem LocatedRange.occupied {n h l u:ℕ} {x:Fin n→ℂ} {I:GridKey} (r:LocatedRange x h I l u):
    l<u ↔ ∃ i:Fin n,sourceKey (cellWidth h) (x i)=I:=by
  constructor
  · intro pass
    let j:Fin n:=⟨l,lt_of_lt_of_le pass r.cap⟩
    exact ⟨_,(r.exactly j).mp ⟨le_rfl,pass⟩⟩
  · rintro ⟨i,hit⟩
    let j:=(spatialPermutation x h).symm i
    have range: l≤j.val ∧ j.val<u:=(r.exactly j).mpr (by simpa [j] using hit)
    omega

theorem locate_offset {n:ℕ} (x:Fin n→ℂ) (h start K:ℕ) (I:GridKey) (o:Offset K) (a:MachineState) (pc:a.pc=0)
    (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a):
    let key:=offsetCell K I o
    let B:=start+h*levelStorageWords n
    ∃ t f,execute (locateOffset K o) t a=some f ∧ Halted (locateOffset K o) f ∧
      t≤16*Nat.clog 2 (n+1)+55 ∧ f.memory=a.memory ∧
      LocatedRange x h key (f.indices 190436) (f.indices 190360) ∧
      f.indices 114352=levelSortedBase B n a.memory ∧
      (∀ k,k∉lookupIndexChanges → k∉heapChanges → k≠190438 → k≠190436 → f.indices k=a.indices k) ∧
      ∀ k,k∉lookupRealChanges → k≠190361 → k≠190363 → k≠190438 → f.registers k=a.registers k:=by
  intro key B
  let H:=Nat.clog 2 (n+1)
  obtain ⟨v,b,select,hb,vc,bm,ptr,bank,dep,code,bi,br⟩:=select_window_offset x h start K I o a pc ready
  let e:={b with pc:=0}
  have em:e.memory=a.memory:=bm
  have heap:HeapKeys H (e.indices 190362) (paddedCellKeys x h) e.memory:=by
    change HeapKeys H (b.indices 190362) _ e.memory;rw [ptr,em];exact ready.stored.tree
  have sentinel:(lookupCode h key:ℝ)+1≤paddedCellKeys x h n:=by
    have endp:¬n<(sortedCells x h).length:=by simp [sorted_cells_length]
    rw [paddedCellKeys,dif_neg endp];exact lookup_code_cut h key
  obtain ⟨w,f,lookup,hf,wc,fm,order,fit,mean,fi,fr⟩:=find_cell_range e rfl H n (paddedCellKeys x h) (lookupCode h key)
    code dep ((bi 190365 (by decide)).trans ready.leaves) heap (padded_keys_sorted x h rad) (padded_leaf_count n).1
    sentinel (by intro j below;obtain ⟨v,hv,_⟩:=padded_keys_integral x h j below;exact ⟨_,hv⟩)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ select hb lookup,halted_sequence _ _ _ hf,?_,fm.trans em,?_,
    (fi 114352 (by decide) (by decide) (by decide)).trans bank,?_,?_⟩
  · change v+1+w≤16*H+55;omega
  · exact ⟨order,fit,fun j=>(mean j.val j.isLt).trans (lookup_code_matches x h key j rad)⟩
  · intro k q r u y;exact (fi k r u y).trans (bi k q)
  · intro k q r u y;exact (fr k (by tauto) (by tauto) (by tauto)).trans (br k q)
end NLARootBatch.MomentGeometry
end
