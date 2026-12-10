module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialOrdinalListsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBuildInverseRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFirstRankMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def makeIndexedWindow:=sequenceProgram makeCellLists buildInverseRows
structure IndexedWindow {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(j:Fin k)(s:MachineState) where
  rows:List (Fin k)
  cols:List (Fin k)
  storage:SpatialOrdinalRows rows cols s
  rowUnique:rows.Nodup
  colUnique:cols.Nodup
  rowKeys:∀i,i∈rows ↔ sourceKey (cellWidth h) (x i)∈neighbors 40 (sortedRankCell x h j)
  colKeys:∀i,i∈cols ↔ sourceKey (cellWidth h) (x i)=sortedRankCell x h j
  first:s.indices 190521=j.val
  mapLive:s.indices 191000+k≤s.indices 31
  inverse:StoredInverse rows (s.indices 191000) s.memory

def indexedWindowClock (k rows cols:ℕ):ℕ:=
  6562*(16*Nat.clog 2 (k+1)+66)+11*(rows+cols)+rows*(23+11*Nat.clog 2 (k+1))+24

theorem make_indexed_window {k:ℕ}(x:Fin k→ℂ)(h start:ℕ)(j:Fin k)(a:MachineState)(pc:a.pc=0)
    (rad:∀i,‖x i‖≤2)(ready:WindowReady x h start (sortedRankCell x h j) a)(first:FirstCellRank x h j):
    ∃(t:ℕ)(f:MachineState)(book:IndexedWindow x h j f),execute makeIndexedWindow t a=some f ∧ Halted makeIndexedWindow f ∧
      t≤ indexedWindowClock k book.rows.length book.cols.length ∧
      f.indices 190480=a.indices 31 ∧ f.indices 190482=a.indices 31+book.rows.length ∧
      f.indices 191000=a.indices 31+book.rows.length+book.cols.length ∧
      f.indices 31=a.indices 31+book.rows.length+book.cols.length+k ∧ (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      (∀i,windowIndexKept i → i∉windowBookFields → inverseIndexKept i → i∉[191004,191000,31,180012,181220,183048] → f.indices i=a.indices i) ∧
      (∀i,windowRealKept i → inverseRealKept i → f.registers i=a.registers i):=by
  obtain ⟨u,g,lists,ex,hg,cu,base,old,idx,reg⟩:=make_cell_lists x h start (sortedRankCell x h j) a pc rad ready
  let g0:MachineState:={g with pc:=0}
  have rows:=SpatialOrdinalRows.of_lists lists
  have k0:g0.indices 190490=k:=(idx _ (by decide) (by decide)).trans ready.dimension
  obtain ⟨v,f,add,hf,vc,inv,top,positions,frame,fix,fr⟩:=build_inverse_rows lists.rows g0 rfl k0 lists.rowCount lists.rowUnique lists.rowWords rows.rowLive
  let out:=relocateState makeCellLists.length f
  have grow:g.indices 31≤out.indices 31:=(Nat.le_add_right (g0.indices 31) k).trans_eq top.symm
  have byFresh(z:ℕ)(hz:z<g.indices 31):out.memory z=g.memory z:=frame _ (Or.inl hz)
  have ports:∀i∈[190480,190481,190482,190483,190521],out.indices i=g.indices i:=by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact fix _ (by decide) (by decide)
  have cards:SpatialOrdinalRows lists.rows lists.cols out:=rows.transport grow
    (fun i hi=>ports i (List.mem_append_left [190521] hi)) byFresh
  obtain ⟨upper,slice⟩:=lists.rankSlice
  have firstHere:j.val=g.indices 190521:=(first_rank_of_slice x _ _ slice j rfl).mp first
  have rank:out.indices 190521=j.val:=(ports _ (by decide)).trans firstHere.symm
  have pos:StoredInverse lists.rows (out.indices 191000) out.memory:=by change StoredInverse _ (f.indices 191000) f.memory;rw [inv];exact positions
  have live:out.indices 191000+k≤out.indices 31:=by change f.indices 191000+k≤f.indices 31;rw [inv,top]
  let book:IndexedWindow x h j out:=⟨lists.rows,lists.cols,cards,lists.rowUnique,lists.colUnique,lists.rowKeys,lists.colKeys,rank,live,pos⟩
  have colptr:g.indices 190482=a.indices 31+lists.rows.length:=lists.adjacency.symm.trans (congrArg (fun z=>z+_) base)
  have frontier:g.indices 31=a.indices 31+lists.rows.length+lists.cols.length:=lists.live.symm.trans (congrArg (fun z=>z+_) colptr)
  refine ⟨_,out,book,execute_sequence _ _ _ _ _ _ _ ex hg add,halted_sequence _ _ _ hf,?_,(ports _ (by decide)).trans base,
    (ports _ (by decide)).trans colptr,inv.trans frontier,top.trans (congrArg (fun z=>z+k) frontier),?_,?_,?_⟩
  · change u+1+v≤ indexedWindowClock k lists.rows.length lists.cols.length;unfold indexedWindowClock;omega
  · intro z hz;exact (byFresh _ (by rw [frontier];omega)).trans (old _ hz)
  · intro i w b k0 ex;exact (fix _ k0 ex).trans (idx _ w b)
  · intro i w k0;exact (fr i k0).trans (reg i w)
end NLARootBatch.MomentConstruction
end
