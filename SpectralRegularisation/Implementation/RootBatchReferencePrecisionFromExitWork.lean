module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionTableWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator BigOperators

/-- The fixed producer starts directly on the actual flag-two selector state.
It allocates both sort buffers and writes the records with their original
labels. The time estimate charges the executed inner comparisons and writes. -/
theorem from_batch_exit {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready selected : MachineState} (obs : RoundObservation p A base k b ready selected)
    (flag : selected.indices 114016=2) (level : selected.indices 91010=p.L) :
    ∃ (t : ℕ) (s : MachineState), execute program t {selected with pc:=0}=some s ∧
      Halted program s ∧ Table {selected with pc:=0} (weight ready) s ∧
      t≤16+982*p.n*p.L ∧
      (∑ i : Fin p.n, recordBits p.L (weight ready i)) ≤ 322*p.n*p.L := by
  have n := obs.result.cache.stable.dimension.trans obs.scan_dimension
  have weights:=observed_batch_precision obs flag
  have sep : selected.indices 114012 + selected.indices 0 ≤ selected.indices 31 := by
    rw [obs.result.cache.stable.weight_pointer,obs.result.cache.stable.frontier,
      obs.result.cache.stable.dimension]
    omega
  have read (i : ℕ) (hi : i < selected.indices 0) :
      selected.memory (selected.indices 114012+i)=(weight ready i:ℝ) := by
    let idx : Fin p.n := ⟨i,hi.trans_le n.le⟩
    exact weights.2.1 idx
  obtain ⟨s,run,halt,table⟩:=table_execution {selected with pc:=0} (weight ready) rfl sep read
  refine ⟨_,s,run,halt,table,?_,weights.1⟩
  change 16+fillTicks (selected.indices 91010) (weight ready) (selected.indices 0) ≤ _
  rw [n,level]
  exact table_clock p.n p.L (weight ready) weights.1 p.level_positive

end NLARootBatch.ReferencePrecisionMachine
end
