module

public import SpectralRegularisation.Implementation.RootBatchPrecisionRecordSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open NLAFastL1Record

theorem sorted_records_nodup {N : ℕ} (level : Fin N → ℕ) :
    (sortedPrecisionRecords level).Nodup := by
  apply (List.mergeSort_perm (precisionRecords level) _).nodup_iff.mpr
  exact (List.nodup_finRange N).map (record_injective level)

/-- The original reference label carried by an actually sorted record.
Its unique numerical label field also supplies its runtime decoding. -/
def sortedSource {N : ℕ} (level : Fin N → ℕ)
    (k : Fin (sortedPrecisionRecords level).length) : Fin N :=
  Classical.choose ((sorted_mem level ((sortedPrecisionRecords level).get k)).mp
    (List.get_mem (sortedPrecisionRecords level) k))

theorem sorted_source_record {N : ℕ} (level : Fin N → ℕ)
    (k : Fin (sortedPrecisionRecords level).length) :
    precisionRecord (level (sortedSource level k)) (sortedSource level k).val =
      (sortedPrecisionRecords level).get k :=
  Classical.choose_spec ((sorted_mem level ((sortedPrecisionRecords level).get k)).mp
    (List.get_mem (sortedPrecisionRecords level) k))

theorem sorted_source_bijective {N : ℕ} (level : Fin N → ℕ) :
    Function.Bijective (sortedSource level) := by
  constructor
  · intro i j same
    apply (sorted_records_nodup level).injective_get
    rw [←sorted_source_record level i, ←sorted_source_record level j, same]
  · intro i
    have mem := (sorted_mem level (precisionRecord (level i) i.val)).mpr ⟨i,rfl⟩
    obtain ⟨k, eq⟩ := List.mem_iff_get.mp mem
    exact ⟨k, record_injective level ((sorted_source_record level k).trans eq)⟩

def sortedPermutation {N : ℕ} (level : Fin N → ℕ) : Equiv.Perm (Fin N) :=
  (finCongr (sorted_length level).symm).trans
    (Equiv.ofBijective (sortedSource level) (sorted_source_bijective level))

theorem sorted_source_descending {N : ℕ} (level : Fin N → ℕ) :
    Antitone (fun k => level (sortedSource level k)) := by
  intro i j order
  by_cases eq : i = j
  · subst j; rfl
  have rel := (sorted_pairwise level).rel_get_of_lt (lt_of_le_of_ne order eq)
  rw [←sorted_source_record level i, ←sorted_source_record level j] at rel
  exact record_le_descending _ _ _ _ rel

end NLARootBatch.PrecisionGroups
end
