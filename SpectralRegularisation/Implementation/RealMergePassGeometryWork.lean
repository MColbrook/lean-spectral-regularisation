module

public import SpectralRegularisation.Implementation.RealMergeMemoryWork
public import SpectralRegularisation.Implementation.RealMergePassSetupWork

@[expose] public section

/-! Array-slice facts for the executed bottom-up merge pass. Source and
destination are whole disjoint arrays; every clipped pair is therefore a
legal input to the already checked ordinary-array merge kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassGeometry
open NLARealMergeMemory NLARealMergePassSetup

theorem middle_bounds (n width offset : ℕ) (h : offset ≤ n) :
    offset ≤ middle n width offset ∧ middle n width offset ≤ n := by
  unfold middle
  omega

theorem finish_bounds (n width offset : ℕ) (h : offset ≤ n) :
    middle n width offset ≤ finish n width offset ∧ finish n width offset ≤ n := by
  have hm := middle_bounds n width offset h
  unfold finish
  omega

theorem finish_eq_min (n width offset : ℕ) :
    finish n width offset=min (offset+(width+width)) n := by
  by_cases h : offset+width ≤ n
  · simp [finish,middle,min_eq_left h,Nat.add_assoc]
  · have hn : n ≤ offset+width := by omega
    simp [finish,middle,min_eq_right hn,min_eq_right (by omega : n ≤ n+width),
      min_eq_right (by omega : n ≤ offset+(width+width))]

theorem finish_progress (n width offset : ℕ) (hW : 0 < width) (h : offset < n) :
    offset < finish n width offset := by
  rw [finish_eq_min]
  omega

theorem span_sum (n width offset : ℕ) (h : offset ≤ n) :
    (middle n width offset-offset)+(finish n width offset-middle n width offset)=
      finish n width offset-offset := by
  have hm:=middle_bounds n width offset h
  have hf:=finish_bounds n width offset h
  omega

theorem reads_take (memory : ℕ → ℝ) (source : ℕ) (xs : List ℝ) (count : ℕ)
    (h : Reads memory source xs) : Reads memory source (xs.take count) := by
  induction count generalizing source xs with
  | zero => simp [Reads]
  | succ count ih =>
    cases xs with
    | nil => simp [Reads]
    | cons x xs =>
      have hh:=reads_head memory source x xs h
      have ht:=ih (source+1) xs (reads_tail memory source x xs h)
      intro j hj
      cases j with
      | zero => simpa using hh
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j (by simpa using hj)

theorem reads_drop (memory : ℕ → ℝ) (source : ℕ) (xs : List ℝ) (offset : ℕ)
    (h : Reads memory source xs) : Reads memory (source+offset) (xs.drop offset) := by
  induction offset generalizing source xs with
  | zero => simpa using h
  | succ offset ih =>
    cases xs with
    | nil => simp [Reads]
    | cons x xs =>
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (source+1) xs (reads_tail memory source x xs h)

theorem reads_slice (memory : ℕ → ℝ) (source : ℕ) (xs : List ℝ) (offset count : ℕ)
    (h : Reads memory source xs) :
    Reads memory (source+offset) ((xs.drop offset).take count) :=
  reads_take memory (source+offset) (xs.drop offset) count (reads_drop memory source xs offset h)

theorem left_slice_length (xs : List ℝ) (width offset : ℕ) (h : offset ≤ xs.length) :
    ((xs.drop offset).take (middle xs.length width offset-offset)).length=
      middle xs.length width offset-offset := by
  have hm:=middle_bounds xs.length width offset h
  simp only [List.length_take,List.length_drop]
  omega

theorem right_slice_length (xs : List ℝ) (width offset : ℕ) (h : offset ≤ xs.length) :
    ((xs.drop (middle xs.length width offset)).take
      (finish xs.length width offset-middle xs.length width offset)).length=
      finish xs.length width offset-middle xs.length width offset := by
  have hf:=finish_bounds xs.length width offset h
  simp only [List.length_take,List.length_drop]
  omega

theorem pair_separation (source destination n offset mid last : ℕ)
    (hO : offset ≤ mid) (hM : mid ≤ last) (hF : last ≤ n)
    (h : destination+n ≤ source ∨ source+n ≤ destination) :
    (destination+offset+((mid-offset)+(last-mid)) ≤ source+offset ∨
       source+offset+(mid-offset) ≤ destination+offset) ∧
    (destination+offset+((mid-offset)+(last-mid)) ≤ source+mid ∨
       source+mid+(last-mid) ≤ destination+offset) := by
  rcases h with h|h
  · constructor <;> left <;> omega
  · constructor <;> right <;> omega

theorem chunk_write_preserves_source (memory : ℕ → ℝ) (source destination : ℕ)
    (xs words : List ℝ) (offset : ℕ) (hEnd : offset+words.length ≤ xs.length)
    (hRead : Reads memory source xs)
    (h : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    Reads (writeList memory (destination+offset) words) source xs := by
  apply reads_writeList memory source (destination+offset) xs words hRead
  rcases h with h|h
  · left;omega
  · right;omega

end NLARealMergePassGeometry
end
