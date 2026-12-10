module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryFromSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector

theorem NumeratorRows.transport {n r l start count matrix poles F : ℕ} {D : SourceData n r l}
    {left : Bool} {levels : Fin n→ℕ} {a f : ℕ→ℝ} (s : NumeratorRows left D levels start count matrix poles a)
    (source : matrix+2*(count*numeratorWidth left r l)≤F) (nodes : poles+2*count≤F)
    (mem : ∀ k,k<F → f k=a k) : NumeratorRows left D levels start count matrix poles f := by
  constructor
  · intro u hu i pos j hj
    have endrow:=Nat.mul_le_mul_right (numeratorWidth left r l) hu
    rw [Nat.succ_mul] at endrow
    exact (pair_preserved _ _ _ _ (mem _ (by omega)) (mem _ (by omega))).trans (s.words u hu i pos j hj)
  · intro u hu i pos
    exact (pair_preserved _ _ _ _ (mem _ (by omega)) (mem _ (by omega))).trans (s.nodes u hu i pos)

theorem observed_group_bit_budget (p : Parameters) (ready : MachineState) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    ∀ g : Fin (groupCount (orderedLevel levels)), (2*p.n)^4≤2^(2^groupLevel (orderedLevel levels) g) := by
  intro levels g
  let level:=orderedLevel levels
  let k : Fin (groupSize level g):=⟨0,group_size_positive level g⟩
  let i:=column level g k
  have equality : level i=groupLevel level g:=column_level level (ordered_level_antitone levels) g k
  have bound:= (observed_table_dimension_budget p ready i).2
  change (2*p.n)^4≤2^(2^(level i)) at bound
  rw [equality] at bound
  exact bound
end NLARootBatch.ReferenceTransport
end
