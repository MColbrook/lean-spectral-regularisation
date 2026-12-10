module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellLevelStorageWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCreateCellHeapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def allocateCellHeap:=sequenceProgram (program describeHeap) (sequenceProgram gridLogProgram (program reserveHeap))
def heapAllocationChanges:List ℕ:=[31,180012,190362,190365,190380,190381,190382,190383,190384,190385,190425,190430,190431]
theorem allocate_cell_heap (a:MachineState) (pc:a.pc=0) (m:ℕ) (dim:a.indices 114310=m):
    let H:=Nat.clog 2 (m+1)
    let P:=2^H
    ∃ t f,execute allocateCellHeap t a=some f ∧ Halted allocateCellHeap f ∧ t≤4*H+17 ∧
      f.indices 190425=H ∧ f.indices 190365=P ∧ f.indices 180012=P ∧ f.indices 190362=a.indices 31 ∧
      f.indices 31=a.indices 31+2*P ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ j,j∉heapAllocationChanges → f.indices j=a.indices j:=by
  intro H P
  obtain ⟨first,hb,_⟩:=program_correct describeHeap a pc
  let b:={run describeHeap a with pc:=0}
  obtain ⟨tar,base,bm,br,bi⟩:=describe_heap a
  have ba:b.indices 190381=2:=base
  have targ:b.indices 190380=m+1:=by rw [←dim];exact tar
  obtain ⟨c,log,hc,clog,_,power,cm,cr,ci⟩:=execute_grid_log b rfl 2 (m+1) ba targ (by decide)
  let e:={c with pc:=0}
  obtain ⟨last,hh,_⟩:=program_correct reserveHeap e rfl
  obtain ⟨depth,size,count,dst,front,fm,fr,fi⟩:=reserve_heap e H clog power
  have old:e.indices 31=a.indices 31:=(ci 31 (by decide)).trans (bi 31 (by decide))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb (execute_sequence _ _ _ _ _ _ _ log hc last),
    halted_sequence _ _ _ (halted_sequence _ _ _ hh),?_,depth,size,count,dst.trans old,?_,fm.trans (cm.trans bm),
    fr.trans (cr.trans br),?_⟩
  · change 3+1+(4*H+5+1+7)≤_;omega
  · change (run reserveHeap e).indices 31=_;rw [front,old]
  · intro j out
    have notj:j∉[190430,190425,190365,180012,190362,31]:=by intro yes;apply out;simp [heapAllocationChanges] at *;tauto
    have entries:j∉[190380,190381,190431]:=by intro yes;apply out;simp [heapAllocationChanges] at *;tauto
    have safe:j<190382 ∨ 190385<j:=by simp [heapAllocationChanges] at out;omega
    exact (fi j notj).trans ((ci j safe).trans (bi j entries))

theorem padded_leaf_count (m:ℕ):
    m<2^(Nat.clog 2 (m+1)) ∧ 2^(Nat.clog 2 (m+1))≤2*(m+1):=by
  let H:=Nat.clog 2 (m+1)
  have upper:m+1≤2^H:=Nat.le_pow_clog (by decide) _
  refine ⟨(show m<2^H from upper),?_⟩
  change (2:ℕ)^H≤_
  cases eq:H with
  | zero=>simp only [pow_zero];omega
  | succ k=>
    have ck:k<Nat.clog 2 (m+1):=by change k<H;omega
    have sm:2^k<m+1:=Nat.pow_lt_of_lt_clog ck
    rw [pow_succ];omega
end NLARootBatch.MomentGeometry
end
