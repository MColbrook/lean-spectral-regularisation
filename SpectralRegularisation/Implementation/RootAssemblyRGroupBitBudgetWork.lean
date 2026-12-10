module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork
public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.ReferencePrecision
  NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem observed_group_dimension_budget (p : Parameters) (ready : MachineState) :
    let levels := orderedLevel (fun i : Fin p.n => recordLevel p.L (weight ready i))
    ∀ g : Fin (groupCount levels), (2*p.n)^4 ≤ 2^(2^groupLevel levels g) := by
  intro levels g
  obtain ⟨i,rfl⟩ := group_surjective levels g
  rw [level_of_group]
  exact (observed_table_dimension_budget p ready i).2

end NLARootBatch.ReferenceTransport
end
