module

public import SpectralRegularisation.Implementation.RootBatchFrozenGroupsFromPrefixWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalSourceRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
structure PaperRow.ReadSpans {N : ℕ} (s : PaperRow N) (a : MachineState) (left : Bool) (B : ℕ) : Prop where
  records : ∀ j≤s.count,(allocatedTarget a).indices 133001+21*j+21≤B
  groups : ∀ j<s.count,GroupReadBounds (s.groups j) (storedScene (groupAt (allocatedTarget a) j) (s.fields j)) left B
  finalCols : ∀ p,(storedScene (groupAt (allocatedTarget a) s.count) s.finalFields).indices (columnPort p)+N≤B
  finalBias : ∀ p,(storedScene (groupAt (allocatedTarget a) s.count) s.finalFields).indices (biasPort p)+N≤B

theorem PaperRow.Inputs.from_prefix {N B : ℕ} {s : PaperRow N} {a f : MachineState} {left : Bool}
    (old : s.Inputs a left) (spans : s.ReadSpans a left B)
    (fr : GroupEntryPrefix (allocatedTarget a) (allocatedTarget f) B) (bound : B≤(allocatedTarget a).indices 132797)
    (cnt : f.indices 133002=a.indices 133002) (top : f.indices 31=a.indices 31)
    (panel : directionSlot (allocatedTarget f) left=directionSlot (allocatedTarget a) left) :
    s.Inputs f left:=by
  let A:=allocatedTarget a
  let F:=allocatedTarget f
  have m : GroupWordFrame (storedScene (groupAt A s.count) s.finalFields) (storedScene (groupAt F s.count) s.finalFields) B:=
    fr.scene s.count s.finalFields (spans.records s.count le_rfl)
  have cols (p : Bool) : (storedScene (groupAt F s.count) s.finalFields).indices (columnPort p)=
      (storedScene (groupAt A s.count) s.finalFields).indices (columnPort p):=by
    cases p <;> first | exact m.directory (3,132707) (by decide +kernel) | exact m.directory (4,132708) (by decide +kernel)
  have bias (p : Bool) : (storedScene (groupAt F s.count) s.finalFields).indices (biasPort p)=
      (storedScene (groupAt A s.count) s.finalFields).indices (biasPort p):=by
    cases p <;> first | exact m.directory (5,132709) (by decide +kernel) | exact m.directory (6,132710) (by decide +kernel)
  refine ⟨cnt.trans old.count,old.groups.from_prefix fr bound (fun j hj=>spans.records j hj.le) spans.groups,?_,
    fr.directory_words s.count s.finalFields (spans.records _ le_rfl) old.lastWords,
    m.basis spans.finalCols spans.finalBias old.finalTable,?_,?_,?_,old.occupied,old.budget,old.coefficient,old.columnError,old.idealNorm,old.gram,?_⟩
  · rw [fr.directory,top];exact old.lastRecord
  · intro p;change (storedScene (groupAt F s.count) s.finalFields).indices (columnPort p)+N≤f.indices 31
    rw [cols,top];exact old.columnSpan p
  · intro p;change (storedScene (groupAt F s.count) s.finalFields).indices (biasPort p)+N≤f.indices 31
    rw [bias,top];exact old.biasSpan p
  · obtain ⟨p⟩:=old.partition
    refine ⟨⟨p.labels,p.column,p.upper,p.table,?_⟩⟩
    intro j k
    have frame:=fr.scene j.val (s.fields j.val) (spans.records j.val j.isLt.le)
    rw [frame.original (spans.groups j.val j.isLt) k.val k.isLt]
    exact p.source j k
  · rw [panel,top];exact old.output
end NLARootBatch.Packed
end
