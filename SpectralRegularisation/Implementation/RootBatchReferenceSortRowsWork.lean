module

public import SpectralRegularisation.Implementation.RootBatchPrecisionRecordSortWork
public import SpectralRegularisation.Implementation.FastL1RecordMergePassGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecisionMachine
open NLAFastL1Record NLAFastL1RecordMemory NLARootBatch.PrecisionGroups

theorem pointwise_records (mem : ℕ→ℝ) (base : ℕ) (rs : List Record)
    (words : ∀ (i : ℕ) (hi : i < rs.length), readRecord mem base i = rs[i]) :
    ReadsRows mem base rs := by
  induction rs generalizing base with
  | nil => exact readsRows_nil mem base
  | cons a tail ih =>
    apply NLAFastL1RecordMergePassGeometry.reads_cons
    · have first := words 0 (by simp)
      simpa only [List.getElem_cons_zero] using first
    · apply ih
      intro i hi
      have later := words (i+1) (by simpa using hi)
      have relocate : readRecord mem (base+3) i=readRecord mem base (i+1) := by
        unfold readRecord
        rw [show base+3+3*i=base+3*(i+1) by omega]
      rw [relocate]
      simpa using later

/-- The three output words of each physical row realize precisely the record
ABI expected by the separately proved 79-instruction sorting program. -/
theorem precision_records_of_words {n : ℕ} (mem : ℕ→ℝ) (a : ℕ) (level : Fin n→ℕ)
    (records : ∀ i : Fin n, mem (a+3*i.val)=-(level i : ℝ) ∧
      mem (a+3*i.val+1)=(i.val : ℝ) ∧ mem (a+3*i.val+2)=((2^(level i):ℕ):ℝ)) :
    ReadsRows mem a (precisionRecords level) := by
  apply pointwise_records
  intro k valid
  have hk : k < n := by simpa [precisionRecords] using valid
  let i : Fin n := ⟨k,hk⟩
  obtain ⟨key,label,bits⟩ := records i
  change mem (a+3*k)=_ at key
  change mem (a+3*k+1)=_ at label
  change mem (a+3*k+2)=_ at bits
  simp [readRecord,precisionRecords,precisionRecord,key,label,bits,i]

end NLARootBatch.ReferencePrecisionMachine
end
