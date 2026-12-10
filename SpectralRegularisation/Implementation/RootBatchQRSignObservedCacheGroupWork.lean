module

public import SpectralRegularisation.Implementation.RootBatchQRSignObservedBasisBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork
public import SpectralRegularisation.Implementation.RootBatchQRSignCacheOriginalInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem observed_cache_group {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),
    let m:=groupSize lev g
    let start:=runStart lev g
    let bits:=2^groupLevel lev g
    let labels:=signOriginalLabel level start
    SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen a →
    a.indices 179000=p.n → a.indices 179001=m → a.indices 179010=start → a.indices 178103=bits →
    a.indices 179012=a.indices 114352 →
    ∃ t f,execute (signBuildCache side) t a=some f ∧ Halted (signBuildCache side) f ∧ t≤signBuildCachePrice p.n m bits ∧
      SignCacheData f.memory (a.indices 31) p.n m bits side (fun i j=>signOriginalEntry a side p.n (labels i) j) ∧
      f.indices 31=signCacheTop (a.indices 31) p.n m ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro level lev g m start bits labels src dim width pos precision table
  have inRange (i : ℕ) (hi : i<m) : start+i<p.n:=(NLARootBatch.OccupiedGroups.column lev g ⟨i,hi⟩).isLt
  have label (i : ℕ) (hi : i<m) : labels i=(sortedPermutation level ⟨start+i,inRange i hi⟩).val:=by simp [labels,signOriginalLabel,inRange i hi]
  have addr (i : ℕ) : signLabelAddr a i=a.indices 114352+3*(start+i)+1:=by unfold signLabelAddr;rw [pos,table];ring
  have positive : 0<m:=group_size_positive lev g
  let k:=NLARootBatch.OccupiedGroups.column lev g ⟨0,positive⟩
  have budget : (2*p.n)^4≤2^bits:=by
    have step:= (observed_table_dimension_budget p ready k).2
    have lv : lev k=groupLevel lev g:=column_level lev (ordered_level_antitone level) g _
    change (2*p.n)^4≤2^(2^(lev k)) at step;rw [lv] at step;exact step
  refine build_indexed_cache_from_original a pc side p.n m bits labels dim width (by have:=p.order;omega) precision budget ?_ ?_ ?_ ?_ ?_
  · intro i hi;rw [addr,label i hi];exact (sorted_precision_fields level a.memory (a.indices 114352) src.rows ⟨start+i,inRange i hi⟩).2.1
  · intro i hi;rw [addr];have lim:=src.table;have fr:=src.live;have lr:=inRange i hi;omega
  · have fr:=src.live;cases side
    · have l:=src.left;change a.indices 120003+2*(p.n*p.n)≤_;nlinarith
    · have r:=src.right;change a.indices 120002+2*(p.n*p.n)≤_;nlinarith
  · intro i hi;rw [label i hi];exact (sortedPermutation level ⟨start+i,inRange i hi⟩).isLt
  · intro i hi j hj
    exact observed_group_entry_bound obs flag side a src.physical_right src.physical_left g ⟨i,hi⟩ ⟨j,hj⟩
end NLARootBatch.Packed
end
