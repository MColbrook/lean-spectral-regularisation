module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapAllocationWork
public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellKeysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFastL1Record NLAFastL1RecordMemory
def buildSortedIndex:=sequenceProgram allocateCellHeap createCellHeap

theorem sorted_rows_prefix {n:ℕ} (x:Fin n→ℂ) (h ptr top:ℕ) {m f:ℕ→ℝ}
    (stored:ReadsRows m ptr (sortedCells x h)) (fit:ptr+3*n≤top) (frame:∀ z,z<top → f z=m z):
    ReadsRows f ptr (sortedCells x h):=by
  apply read_rows_of_records
  intro j hj
  have known:=NLARootBatch.PrecisionGroups.read_stored_row m ptr (sortedCells x h) j hj stored
  have lim:j<n:=by simpa [sorted_cells_length] using hj
  apply Eq.trans _ known
  unfold readRecord
  rw [frame _ (by omega),frame _ (by omega),frame _ (by omega)]

theorem build_sorted_index {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (a:MachineState) (pc:a.pc=0)
    (nrow:a.indices 114310=n) (radix:a.registers 190368=(2:ℝ)^h)
    (records:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (room:a.indices 114352+3*n≤a.indices 31):
    let H:=Nat.clog 2 (n+1)
    let P:=2^H
    let B:=a.indices 31
    ∃ t f,execute buildSortedIndex t a=some f ∧ Halted buildSortedIndex f ∧ t≤4*H+24*P+30 ∧
      f.indices 190425=H ∧ f.indices 190365=P ∧ f.indices 190362=B ∧ f.indices 31=B+2*P ∧
      f.indices 114352=a.indices 114352 ∧ ReadsRows f.memory (f.indices 114352) (sortedCells x h) ∧
      HeapKeys H B (paddedCellKeys x h) f.memory ∧
      (∀ z,z<B ∨ B+2*P≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉heapAllocationChanges → k∉cellHeapChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉[190371,190374,190375] → f.registers k=a.registers k:=by
  intro H P B
  obtain ⟨u,b,alloc,hb,up,depth,width,cnt,base,top,mem,rr,ix⟩:=allocate_cell_heap a pc n nrow
  let e:={b with pc:=0}
  have rows:e.indices 114352=a.indices 114352:=ix 114352 (by decide)
  have pn:e.indices 114310=n:=(ix 114310 (by decide)).trans nrow
  have key:e.registers 190368=(2:ℝ)^h:=(congrFun rr 190368).trans radix
  have em:e.memory=a.memory:=mem
  have old: e.indices 114352+3*n≤e.indices 190362:=by rw [rows];exact room.trans_eq base.symm
  obtain ⟨v,f,build,hf,vp,heap,keep,fi,fr⟩:=create_cell_heap e rfl H n pn width cnt old
  have leaf:physicalLeafValue n (e.indices 114352) (e.registers 190368) e.memory=paddedCellKeys x h:=by
    funext j;rw [rows,key,em];exact physical_sorted_leaf_values x h _ _ records j
  rw [leaf] at heap
  have same:f.indices 114352=a.indices 114352:=(fi 114352 (by decide)).trans rows
  have source:f.indices 190362=B:=(fi 190362 (by decide)).trans base
  have mm(z:ℕ)(out:z<B ∨ B+2*P≤z):f.memory z=a.memory z:=
    (keep z (by change z<e.indices 190362 ∨ e.indices 190362+2*P≤z;rw [show e.indices 190362=B from base];exact out)).trans (congrFun em z)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ alloc hb build,halted_sequence _ _ _ hf,?_,
    (fi 190425 (by decide)).trans depth,(fi 190365 (by decide)).trans width,source,(fi 31 (by decide)).trans top,same,?_,?_,mm,?_,?_⟩
  · change u+1+v≤_;change u≤4*H+17 at up;change v≤24*P+12 at vp;omega
  · change ReadsRows f.memory (f.indices 114352) _;rw [same];exact sorted_rows_prefix x h _ B records room (fun z hz=>mm z (Or.inl hz))
  · change HeapKeys H B _ f.memory;rw [←show e.indices 190362=B from base];exact heap
  · intro k g1 g2;exact (fi k g2).trans (ix k g1)
  · intro k allow;exact (fr k allow).trans (congrFun rr k)
end NLARootBatch.MomentGeometry
end
