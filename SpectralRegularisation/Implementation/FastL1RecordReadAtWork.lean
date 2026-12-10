module

public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork

@[expose] public section

/-! Typed rank lookup from the actual flat record span. This bridges the
sorter's existing ReadsRows conclusion to ordinary indexed point loads. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordReadAt
open NLAFastL1Record NLAFastL1RecordMemory

theorem readsRows_getD (memory : ℕ → ℝ) (base : ℕ) (xs : List Record) (i : ℕ) (fallback : Record)
    (hi : i<xs.length) (hRead : ReadsRows memory base xs) :
    readRecord memory base i=xs.getD i fallback := by
  induction xs generalizing base i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases i with
    | zero=>
      change readRecord memory base 0=x
      exact reads_head memory base x xs hRead
    | succ i=>
      have hNext:=ih (base+3) i (by simpa using hi) (reads_tail memory base x xs hRead)
      change readRecord memory base (i+1)=xs.getD i fallback
      have hAddress : base+3*(i+1)=base+3+3*i:=by omega
      simpa only [readRecord,hAddress] using hNext

theorem readsRows_frame (old new : ℕ → ℝ) (base : ℕ) (xs : List Record)
    (hRead : ReadsRows old base xs) (hWords : ∀ a,a<3*xs.length → new (base+a)=old (base+a)) :
    ReadsRows new base xs := by
  intro a ha
  have hA : a<3*xs.length:=by simpa only [recordsWords_length] using ha
  rw [hWords a hA]
  exact hRead a ha

end NLAFastL1RecordReadAt
end
