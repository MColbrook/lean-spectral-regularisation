module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFirstSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecisionMachine NLARootBatch.PrecisionGroups NLAFastL1RecordMemory
  NLARootBatch.ReferencePrecision NLARootRecurrentSelector NLAIndividualReferenceSelector

/-- The frozen source view is established by the actual sorter result from
the flag-two selector exit. The same state still contains the matrix data
and all original row norms of the stopped reference. -/
theorem source_view_from_actual_sort {p : Parameters} {A base : CMatrix p.n} {j u t : ℕ}
    {b ready selected s : MachineState} (obs : RoundObservation p A base j b ready selected)
    (scan : execute secondSelector u {b with pc:=0}=some selected) (done : Halted secondSelector selected)
    (ex : execute tableAndSort t {selected with pc:=0}=some s)
    (rows : ReadsRows s.memory (s.indices 114352)
      (sortedPrecisionRecords (fun i : Fin p.n => recordLevel p.L (weight ready i))))
    (pointer : s.indices 114352=selected.indices 31 ∨ s.indices 114352=selected.indices 31+3*p.n)
    (front : s.indices 31=selected.indices 31+6*p.n)
    (memory : ∀ x, x<selected.indices 31 → s.memory x=selected.memory x) :
    SourceView p.n (fun i : Fin p.n => recordLevel p.L (weight ready i))
      (physicalX p.n b) (physicalW p.n b) (physicalValues p.n b) (s.indices 31) s := by
  have sq := sorted_actual_squares obs scan done ex front memory
  obtain ⟨right,left⟩ := sorted_column_space obs ex front memory
  obtain ⟨X,W,vals⟩ := sorted_original_sources obs ex front memory
  have fr := sorted_source_frame ex front memory
  have vp : s.indices 120004=b.indices 120004 :=
    (fr.ports _ (by decide)).trans (obs.frame.ports _ (by decide))
  refine ⟨le_rfl,by omega,sq.1.trans (by omega),right,left,?_,rows,X,W,vals,sq.2⟩
  rw [vp]
  exact obs.live.nodes.trans (obs.frame.grows.trans fr.grows)
end NLARootBatch.ReferenceTransport
end
