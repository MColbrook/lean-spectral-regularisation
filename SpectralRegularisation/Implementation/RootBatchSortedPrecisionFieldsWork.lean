module

public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionPermutationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open NLAFastL1Record NLAFastL1RecordMemory

theorem read_stored_row (memory : ℕ → ℝ) (base : ℕ) (xs : List Record) (i : ℕ)
    (bound : i < xs.length) (stored : ReadsRows memory base xs) :
    readRecord memory base i = xs[i] := by
  induction xs generalizing base i with
  | nil => simp at bound
  | cons r rs ih =>
    cases i with
    | zero => simpa only [List.getElem_cons_zero] using reads_head memory base r rs stored
    | succ i =>
      have tail := reads_tail memory base r rs stored
      have row := ih (base+3) i (by simpa using bound) tail
      have address : base+3*(i+1) = (base+3)+3*i := by omega
      simpa only [readRecord,address,List.getElem_cons_succ] using row

def orderedLevel {N : ℕ} (level : Fin N → ℕ) : Fin N → ℕ := fun i => level (sortedPermutation level i)

theorem ordered_level_antitone {N : ℕ} (level : Fin N → ℕ) : Antitone (orderedLevel level) := by
  intro i j order
  exact sorted_source_descending level (show
    finCongr (sorted_length level).symm i ≤ finCongr (sorted_length level).symm j from order)

/-- Actual sorted memory fields carry the original label permutation,
its descending exponent and the dyadic bit payload. -/
theorem sorted_precision_fields {N : ℕ} (level : Fin N → ℕ) (memory : ℕ → ℝ) (base : ℕ)
    (stored : ReadsRows memory base (sortedPrecisionRecords level)) (i : Fin N) :
    memory (base+3*i.val) = -(orderedLevel level i : ℝ) ∧
      memory (base+3*i.val+1) = ((sortedPermutation level i).val : ℝ) ∧
      memory (base+3*i.val+2) = ((2^(orderedLevel level i) : ℕ) : ℝ) := by
  let k : Fin (sortedPrecisionRecords level).length := finCongr (sorted_length level).symm i
  have bound : i.val < (sortedPrecisionRecords level).length := by rw [sorted_length]; exact i.isLt
  have row := read_stored_row memory base (sortedPrecisionRecords level) i.val bound stored
  have same : readRecord memory base i.val =
      precisionRecord (orderedLevel level i) (sortedPermutation level i).val :=
    row.trans (sorted_source_record level k).symm
  exact ⟨congrArg key same,congrArg label same,congrArg payload same⟩

end NLARootBatch.PrecisionGroups
end
