module

public import SpectralRegularisation
public import Mathlib.Data.List.Sort

@[expose] public section

/-! Ordinary memory specifications for the fixed merge kernel. The lists
are mathematical descriptions of the stored words, not supplied runtime
outputs. Reuses Mathlib's list indexing and function-update identities. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeMemory

def Reads (memory : ℕ → ℝ) (source : ℕ) (xs : List ℝ) : Prop :=
  ∀ j < xs.length, memory (source+j)=xs.getD j 0

def writeList (memory : ℕ → ℝ) (destination : ℕ) : List ℝ → (ℕ → ℝ)
  | [] => memory
  | x::xs => writeList (Function.update memory destination x) (destination+1) xs

theorem writeList_outside (memory : ℕ → ℝ) (destination : ℕ) (xs : List ℝ)
    (k : ℕ) (h : k < destination ∨ destination+xs.length ≤ k) :
    writeList memory destination xs k=memory k := by
  induction xs generalizing memory destination with
  | nil => rfl
  | cons x xs ih =>
    rw [writeList,ih]
    · exact Function.update_of_ne (by simpa using (show k≠destination by
        simp only [List.length_cons] at h
        omega)) _ _
    · simp only [List.length_cons] at h
      omega

theorem writeList_inside (memory : ℕ → ℝ) (destination : ℕ) (xs : List ℝ)
    (j : ℕ) (hj : j < xs.length) :
    writeList memory destination xs (destination+j)=xs.getD j 0 := by
  induction xs generalizing memory destination j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      rw [Nat.add_zero,writeList,writeList_outside _ _ _ _ (Or.inl (by omega))]
      simp
    | succ j =>
      have ht : j < xs.length:=by simpa using hj
      simpa [writeList,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (Function.update memory destination x) (destination+1) j ht

theorem writeList_append (memory : ℕ → ℝ) (destination : ℕ) (xs ys : List ℝ) :
    writeList memory destination (xs++ys)=
      writeList (writeList memory destination xs) (destination+xs.length) ys := by
  induction xs generalizing memory destination with
  | nil => simp [writeList]
  | cons x xs ih =>
    simpa [writeList,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih (Function.update memory destination x) (destination+1)

theorem reads_head (memory : ℕ → ℝ) (source : ℕ) (x : ℝ) (xs : List ℝ)
    (h : Reads memory source (x::xs)) : memory source=x := by
  simpa using h 0 (by simp)

theorem reads_tail (memory : ℕ → ℝ) (source : ℕ) (x : ℝ) (xs : List ℝ)
    (h : Reads memory source (x::xs)) : Reads memory (source+1) xs := by
  intro j hj
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h (j+1) (by simp;omega)

theorem reads_update (memory : ℕ → ℝ) (source destination : ℕ) (xs : List ℝ)
    (value : ℝ) (hRead : Reads memory source xs)
    (hSeparate : destination < source ∨ source+xs.length ≤ destination) :
    Reads (Function.update memory destination value) source xs := by
  intro j hj
  rw [Function.update_of_ne (by omega : source+j≠destination)]
  exact hRead j hj

theorem reads_writeList (memory : ℕ → ℝ) (source destination : ℕ) (xs ys : List ℝ)
    (hRead : Reads memory source xs)
    (hSeparate : destination+ys.length ≤ source ∨ source+xs.length ≤ destination) :
    Reads (writeList memory destination ys) source xs := by
  intro j hj
  rw [writeList_outside _ _ _ _ (by omega)]
  exact hRead j hj

end NLARealMergeMemory
end
