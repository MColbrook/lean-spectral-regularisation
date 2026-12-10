module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualRGroupStepWork
public import SpectralRegularisation.Implementation.RootBatchRDirectoryTariffWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups DeterministicSpectralRegularisation
open NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem actual_r_price_sum {n : ℕ} (level : Fin n→ℕ) :
    (∑ k∈Finset.range (groupCount level),actualRPrice level k)=∑ g,occupiedRBodyPrice level g := by
  rw [←Fin.sum_univ_eq_sum_range (actualRPrice level) (groupCount level)]
  apply Finset.sum_congr rfl;intro k _;rw [actualRPrice,dif_pos k.isLt]

theorem observed_r_traversal_price {p : Parameters} {A B : CMatrix p.n} {j : ℕ} {a ready s : MachineState}
    (obs : RoundObservation p A B j a ready s) (flag : s.indices 114016=2) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    (∑ k∈Finset.range (groupCount lev),actualRPrice lev k)+2*groupCount lev+4≤300000*p.n^2*p.L := by
  intro levels lev
  rw [actual_r_price_sum]
  apply occupied_r_total_price lev p.order p.level_positive (count_le_dimension lev) (height_le_dimension lev)
  · intro g;rw [←height_run_start_size];exact height_le_dimension lev g
  · intro g;have sz:=group_size_positive lev g;have ht:=height_run_start_size lev g;omega
  · exact group_size_positive lev
  · rw [total_bit_precision,sorted_bit_mass];exact (observed_batch_precision obs flag).1
end NLARootBatch.TriangularPreparation
end
