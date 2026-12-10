module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCountWordWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewEntryWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryFromSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecisionMachine NLARootBatch.PrecisionGroups NLAFastL1RecordMemory
  NLARootBatch.ReferencePrecision NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence

def sortedDirectoryProgram : Program := sequenceProgram tableAndSort buildPrecisionDirectory

theorem directory_source_ports {s f : MachineState} {t : ℕ}
    (ex : execute buildPrecisionDirectory t s=some f) :
    ∀ k, k ∈ [114003,114352,120002,120003,120004] → f.indices k=s.indices k := by
  intro k hk
  have safe : programKeepsIndex buildPrecisionDirectory k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
  exact execute_keeps_index _ _ _ _ _ safe ex

/-- From the genuine observed batch exit, write and sort all reference
precision records, discover each occupied run, and preserve the original
source data and physical row norms for the subsequent QR traversal. -/
theorem directory_from_batch_exit {p : Parameters} {A base : CMatrix p.n} {j v : ℕ}
    {b ready selected : MachineState} (obs : RoundObservation p A base j b ready selected)
    (controls : RoundControls p b) (scan : execute secondSelector v {b with pc:=0}=some selected)
    (done : Halted secondSelector selected) (flag : selected.indices 114016=2) :
    let levels := fun i : Fin p.n => recordLevel p.L (weight ready i)
    ∃ (t u : ℕ) (s f : MachineState),
      execute tableAndSort t {selected with pc:=0}=some s ∧ Halted tableAndSort s ∧
      execute sortedDirectoryProgram (t+1+u) {selected with pc:=0}=some f ∧ Halted sortedDirectoryProgram f ∧
      DirectoryComplete (orderedLevel levels) (s.indices 31) (s.indices 31+5*p.n) s.memory f ∧
      f.indices 180013=s.indices 31 ∧
      SourceView p.n levels (physicalX p.n b) (physicalW p.n b) (physicalValues p.n b) (s.indices 31) f ∧
      t≤24+982*p.n*p.L+Nat.clog 2 p.n*(64*p.n+7) ∧ u≤128*(p.n+1)^2 ∧
      (∑ i : Fin p.n, 2^(orderedLevel levels i)) ≤ 322*p.n*p.L := by
  intro levels
  obtain ⟨t,s,ex,halt,count,rows,pointer,front,memory,sortCost,mass⟩ :=
    sort_from_batch_exit_with_count obs flag (rescan_parameter_words controls scan).2
  have before := source_view_from_actual_sort obs scan done ex rows pointer front memory
  let a : MachineState := {s with pc:=0}
  obtain ⟨u,g,eg,hg,dir,ptr,budget⟩ :=
    directory_from_sorted_records levels a rfl count before.table rows
  let f := relocateState tableAndSort.length g
  have keep := directory_source_ports eg
  have after : SourceView p.n levels (physicalX p.n b) (physicalW p.n b) (physicalValues p.n b) (s.indices 31) f := by
    apply before.transport
    · change s.indices 31≤g.indices 31
      rw [dir.frontier];exact Nat.le_add_right _ _
    · intro x hx
      exact dir.memory x (Or.inl hx)
    · exact keep
  refine ⟨t,u,s,f,ex,halt,execute_sequence _ _ _ _ _ _ _ ex halt eg,halted_sequence _ _ _ hg,
    ⟨dir.count,dir.cursor,dir.rows,dir.memory,dir.frontier⟩,ptr,after,sortCost,budget,?_⟩
  rw [sorted_bit_mass];exact mass
end NLARootBatch.ReferenceTransport
end
