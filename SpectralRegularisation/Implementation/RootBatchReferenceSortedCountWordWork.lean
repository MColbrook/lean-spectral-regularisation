module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortFromExitWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionFromExitWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
  NLAFastL1RecordMemory NLAFastL1RecordMergeSortProgram NLABalancedRecoveryStageSequence
open scoped BigOperators Matrix.Norms.L2Operator



/-- Extends sort_from_batch_exit by retaining the dimension word established by the same literal sorter. Complete execution from a priced ordinary selector's flag-two exit to
the sorted dyadic precision records. All matrix and node words below the
old frontier are preserved, and the new allocation covers both sort buffers. -/
theorem sort_from_batch_exit_with_count {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready selected : MachineState} (obs : RoundObservation p A base k b ready selected)
    (flag : selected.indices 114016=2) (level : selected.indices 91010=p.L) :
    let levels := fun i : Fin p.n => recordLevel p.L (weight ready i)
    ∃ (t : ℕ) (f : MachineState), execute tableAndSort t {selected with pc:=0}=some f ∧
      Halted tableAndSort f ∧ f.indices 114310=p.n ∧
      ReadsRows f.memory (f.indices 114352) (sortedPrecisionRecords levels) ∧
      (f.indices 114352=selected.indices 31 ∨ f.indices 114352=selected.indices 31+3*p.n) ∧
      f.indices 31=selected.indices 31+6*p.n ∧
      (∀ x, x < selected.indices 31 → f.memory x=selected.memory x) ∧
      t ≤ 24+982*p.n*p.L+Nat.clog 2 p.n*(64*p.n+7) ∧
      (∑ i : Fin p.n, 2^(levels i)) ≤ 322*p.n*p.L := by
  intro levels
  obtain ⟨u,s,eu,hu,tab,uc,mass⟩:=from_batch_exit obs flag level
  have n := obs.result.cache.stable.dimension.trans obs.scan_dimension
  let f0 : MachineState := {s with pc:=0}
  have rows : ReadsRows f0.memory (selected.indices 31) (precisionRecords levels) := by
    apply precision_records_of_words
    intro i
    have hi : i.val < selected.indices 0 := by rw [n]; exact i.isLt
    have row := tab.rows i hi
    change rowWords s.memory (selected.indices 31) i.val (selected.indices 91010) (weight ready i) at row
    simpa only [level,rowWords,recordBits,levels,f0] using row
  obtain ⟨v,f,ev,hv,sorted,pointer,mem,ix,_,clock⟩:=sort_reference_records levels
    (selected.indices 31) (selected.indices 31+3*p.n) f0 rfl (tab.count.trans n)
    tab.source (by simpa only [n,f0] using tab.scratch) rows (Or.inr le_rfl)
  refine ⟨u+1+v,relocateState program.length f,execute_sequence _ _ _ _ _ _ _ eu hu ev,halted_sequence _ _ _ hv,(ix 114310 (Or.inl (by decide))).trans (tab.count.trans n),sorted,pointer,?_,?_,?_,mass⟩
  · have same := ix 31 (Or.inl (by decide))
    change f.indices 31=s.indices 31 at same
    exact same.trans (by simpa only [n] using tab.frontier)
  · intro x hx
    exact (mem x (Or.inl hx) (Or.inl (by omega))).trans (tab.memory x (Or.inl hx))
  · omega

end NLARootBatch.ReferencePrecisionMachine
end
