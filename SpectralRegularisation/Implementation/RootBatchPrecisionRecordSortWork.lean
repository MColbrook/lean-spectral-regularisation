module

public import SpectralRegularisation.Implementation.FastL1RecordMergeSortRootWork
public import SpectralRegularisation.Implementation.FastL1KeyLabelOrderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeSortRoot NLAFastL1RecordMergeSortProgram

/-- Reference labels travel with the descending dyadic precision key.
The payload is the bit precision b=2^level, not the exponent level. -/
def precisionRecord (level label : ℕ) : Record :=
  mkRecord (-(level : ℝ)) (label : ℝ) ((2^level : ℕ) : ℝ)

def precisionRecords {N : ℕ} (level : Fin N → ℕ) : List Record :=
  (List.finRange N).map (fun i => precisionRecord (level i) i.val)

def sortedPrecisionRecords {N : ℕ} (level : Fin N → ℕ) : List Record :=
  (precisionRecords level).mergeSort (fun u v => decide (u ≤ v))

theorem record_injective {N : ℕ} (level : Fin N → ℕ) :
    Function.Injective (fun i : Fin N => precisionRecord (level i) i.val) := by
  intro i j same
  have labels := congrArg NLAFastL1Record.label same
  change (i.val : ℝ) = (j.val : ℝ) at labels
  apply Fin.ext
  exact_mod_cast labels

theorem sorted_length {N : ℕ} (level : Fin N → ℕ) : (sortedPrecisionRecords level).length = N := by
  simp [sortedPrecisionRecords, precisionRecords]

theorem sorted_mem {N : ℕ} (level : Fin N → ℕ) (r : Record) :
    r ∈ sortedPrecisionRecords level ↔ ∃ i : Fin N, precisionRecord (level i) i.val = r := by
  rw [show r ∈ sortedPrecisionRecords level ↔ r ∈ precisionRecords level from
    (List.mergeSort_perm (precisionRecords level) _).mem_iff]
  simp [precisionRecords]

theorem record_le_descending (e f i j : ℕ)
    (ordered : precisionRecord e i ≤ precisionRecord f j) : f ≤ e := by
  have keys := NLAFastL1Record.key_mono _ _ ordered
  change -(e : ℝ) ≤ -(f : ℝ) at keys
  exact_mod_cast (neg_le_neg_iff.mp keys)

theorem sorted_pairwise {N : ℕ} (level : Fin N → ℕ) :
    (sortedPrecisionRecords level).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) (precisionRecords level)

/-- Reuse and attribution: NLAFastL1RecordMergeSortRoot.sortProgram_correct,
the checked three-word record port of NLARealMergeSortRoot, supplies the
actual fixed 79-entry RAM program. Its tick and frame conclusions are retained. -/
theorem sort_reference_records {N : ℕ} (level : Fin N → ℕ)
    (source destination : ℕ) (s : MachineState) (pc : s.pc = 0)
    (count : s.indices 114310 = N) (src : s.indices 114311 = source)
    (dest : s.indices 114312 = destination)
    (read : ReadsRows s.memory source (precisionRecords level))
    (separate : destination + 3*N ≤ source ∨ source + 3*N ≤ destination) :
    ∃ ticks final, execute sortProgram ticks s = some final ∧ Halted sortProgram final ∧
      ReadsRows final.memory (final.indices 114352) (sortedPrecisionRecords level) ∧
      (final.indices 114352 = source ∨ final.indices 114352 = destination) ∧
      (∀ x, (x < source ∨ source+3*N ≤ x) →
        (x < destination ∨ destination+3*N ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, (i < 114320 ∨ 114373 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ Nat.clog 2 N*(64*N+7)+7 := by
  have length : (precisionRecords level).length = N := by simp [precisionRecords]
  obtain ⟨ticks, final, run, halt, _, rows, ptr, memory, indices, reals, clock⟩ :=
    sortProgram_correct source destination (precisionRecords level) s pc (by simpa [length] using count)
      src dest read (by simpa only [length] using separate)
  exact ⟨ticks, final, run, halt, rows, ptr, by simpa only [length] using memory,
    indices, reals, by simpa only [length] using clock⟩

end NLARootBatch.PrecisionGroups
end
