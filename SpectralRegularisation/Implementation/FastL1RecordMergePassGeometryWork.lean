module

public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork
public import SpectralRegularisation.Implementation.FastL1RecordMergePassSetupWork
public import SpectralRegularisation.Implementation.RealMergePassGeometryWork

@[expose] public section

/-! Three-word record slices. The clipping/progress arithmetic reuses
RealMergePassGeometry; only physical record strides are checked afresh. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassGeometry
open NLAFastL1Record NLAFastL1RecordMemory NLARealMergePassSetup NLARealMergePassGeometry

theorem reads_cons (memory : ℕ → ℝ) (base : ℕ) (r : Record) (rs : List Record)
    (hHead : readRecord memory base 0=r) (hTail : ReadsRows memory (base+3) rs) :
    ReadsRows memory base (r::rs) := by
  have hk:=congrArg key hHead
  have hl:=congrArg label hHead
  have hp:=congrArg payload hHead
  simp only [read_key,read_label,read_payload,Nat.mul_zero,Nat.add_zero] at hk hl hp
  intro i hi
  cases i with
  | zero => simpa [recordsWords_cons,words] using hk
  | succ i =>
    cases i with
    | zero => simpa [recordsWords_cons,words] using hl
    | succ i =>
      cases i with
      | zero => simpa [recordsWords_cons,words] using hp
      | succ i =>
        have ht:=hTail i (by simpa [recordsWords_cons,words] using hi)
        simpa [recordsWords_cons,words,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem reads_take (memory : ℕ → ℝ) (source : ℕ) (xs : List Record) (count : ℕ)
    (h : ReadsRows memory source xs) : ReadsRows memory source (xs.take count) := by
  induction count generalizing source xs with
  | zero => exact readsRows_nil _ _
  | succ count ih =>
    cases xs with
    | nil => exact readsRows_nil _ _
    | cons x xs =>
      exact reads_cons memory source x (xs.take count) (reads_head memory source x xs h)
        (ih (source+3) xs (reads_tail memory source x xs h))

theorem reads_drop (memory : ℕ → ℝ) (source : ℕ) (xs : List Record) (offset : ℕ)
    (h : ReadsRows memory source xs) : ReadsRows memory (source+3*offset) (xs.drop offset) := by
  induction offset generalizing source xs with
  | zero => simpa using h
  | succ offset ih =>
    cases xs with
    | nil => exact readsRows_nil _ _
    | cons x xs =>
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (source+3) xs (reads_tail memory source x xs h)

theorem reads_slice (memory : ℕ → ℝ) (source : ℕ) (xs : List Record) (offset count : ℕ)
    (h : ReadsRows memory source xs) :
    ReadsRows memory (source+3*offset) ((xs.drop offset).take count) :=
  reads_take memory (source+3*offset) (xs.drop offset) count (reads_drop memory source xs offset h)

theorem left_slice_length (xs : List Record) (width offset : ℕ) (h : offset ≤ xs.length) :
    ((xs.drop offset).take (middle xs.length width offset-offset)).length=
      middle xs.length width offset-offset := by
  have hm:=middle_bounds xs.length width offset h
  simp only [List.length_take,List.length_drop]
  omega

theorem right_slice_length (xs : List Record) (width offset : ℕ) (h : offset ≤ xs.length) :
    ((xs.drop (middle xs.length width offset)).take
      (finish xs.length width offset-middle xs.length width offset)).length=
      finish xs.length width offset-middle xs.length width offset := by
  have hf:=finish_bounds xs.length width offset h
  simp only [List.length_take,List.length_drop]
  omega

theorem pair_separation (source destination n offset mid last : ℕ)
    (hO : offset ≤ mid) (hM : mid ≤ last) (hF : last ≤ n)
    (h : destination+3*n ≤ source ∨ source+3*n ≤ destination) :
    (destination+3*offset+3*((mid-offset)+(last-mid)) ≤ source+3*offset ∨
       source+3*offset+3*(mid-offset) ≤ destination+3*offset) ∧
    (destination+3*offset+3*((mid-offset)+(last-mid)) ≤ source+3*mid ∨
       source+3*mid+3*(last-mid) ≤ destination+3*offset) := by
  rcases h with h|h
  · constructor <;> left <;> omega
  · constructor <;> right <;> omega

theorem chunk_write_preserves_source (memory : ℕ → ℝ) (source destination : ℕ)
    (xs rows : List Record) (offset : ℕ) (hEnd : offset+rows.length ≤ xs.length)
    (hRead : ReadsRows memory source xs)
    (h : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ReadsRows (writeRows memory (destination+3*offset) rows) source xs := by
  apply reads_writeRows memory source (destination+3*offset) xs rows hRead
  rcases h with h|h
  · left;omega
  · right;omega

theorem writeRows_append (memory : ℕ → ℝ) (base : ℕ) (xs ys : List Record) :
    writeRows memory base (xs++ys)=writeRows (writeRows memory base xs) (base+3*xs.length) ys := by
  have h:=NLARealMergeMemory.writeList_append memory base (recordsWords xs) (recordsWords ys)
  rw [recordsWords_length] at h
  simpa only [writeRows,recordsWords,List.flatMap_append] using h

end NLAFastL1RecordMergePassGeometry
end
