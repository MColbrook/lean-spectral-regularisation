module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Flat three-word record spans. Existing checked scalar writeList and
frame lemmas are reused directly, with zero repeated memory-proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMemory
open NLAFastL1Record

def ReadsRows (memory : ℕ → ℝ) (base : ℕ) (rs : List Record) : Prop :=
  NLARealMergeMemory.Reads memory base (recordsWords rs)

def writeRows (memory : ℕ → ℝ) (base : ℕ) (rs : List Record) : ℕ → ℝ :=
  NLARealMergeMemory.writeList memory base (recordsWords rs)

theorem recordsWords_cons (r : Record) (rs : List Record) :
    recordsWords (r::rs)=words r++recordsWords rs := rfl

theorem readsRows_nil (memory : ℕ → ℝ) (base : ℕ) : ReadsRows memory base [] := by
  intro i hi
  simp only [recordsWords,List.flatMap_nil,List.length_nil] at hi
  omega

theorem reads_head (memory : ℕ → ℝ) (base : ℕ) (r : Record) (rs : List Record)
    (h : ReadsRows memory base (r::rs)) : readRecord memory base 0=r := by
  have h0:=h 0 (by simp [recordsWords_cons,words])
  have h1:=h 1 (by simp [recordsWords_cons,words])
  have h2:=h 2 (by simp [recordsWords_cons,words])
  have hx : memory base=key r:=by simpa [recordsWords_cons,words] using h0
  have hl : memory (base+1)=label r:=by simpa [recordsWords_cons,words] using h1
  have hy : memory (base+2)=payload r:=by simpa [recordsWords_cons,words] using h2
  simpa only [readRecord,Nat.mul_zero,Nat.add_zero,hx,hl,hy] using record_eta r

theorem reads_tail (memory : ℕ → ℝ) (base : ℕ) (r : Record) (rs : List Record)
    (h : ReadsRows memory base (r::rs)) : ReadsRows memory (base+3) rs := by
  have hFlat : NLARealMergeMemory.Reads memory base
      (key r::label r::payload r::recordsWords rs) := by
    simpa only [ReadsRows,recordsWords_cons,words,List.cons_append,List.nil_append] using h
  have h1:=NLARealMergeMemory.reads_tail memory base _ _ hFlat
  have h2:=NLARealMergeMemory.reads_tail memory (base+1) _ _ h1
  have h3:=NLARealMergeMemory.reads_tail memory (base+1+1) _ _ h2
  simpa only [ReadsRows,Nat.add_assoc] using h3

theorem reads_writeRows (memory : ℕ → ℝ) (source destination : ℕ) (xs ys : List Record)
    (h : ReadsRows memory source xs)
    (hSep : destination+3*ys.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ReadsRows (writeRows memory destination ys) source xs := by
  exact NLARealMergeMemory.reads_writeList memory source destination (recordsWords xs) (recordsWords ys)
    h (by simpa only [recordsWords_length] using hSep)

theorem writeRows_nil (memory : ℕ → ℝ) (base : ℕ) : writeRows memory base []=memory := rfl

theorem writeRows_cons (memory : ℕ → ℝ) (base : ℕ) (r : Record) (rs : List Record) :
    writeRows memory base (r::rs)=writeRows (writeRows memory base [r]) (base+3) rs := by
  simpa only [writeRows,recordsWords_cons,recordsWords,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,words_length] using
    NLARealMergeMemory.writeList_append memory base (words r) (recordsWords rs)

theorem writeRows_outside (memory : ℕ → ℝ) (base : ℕ) (rs : List Record) (a : ℕ)
    (ha : a<base ∨ base+3*rs.length ≤ a) : writeRows memory base rs a=memory a := by
  exact NLARealMergeMemory.writeList_outside memory base (recordsWords rs) a
    (by simpa only [recordsWords_length] using ha)

theorem readsRows_writeRows (memory : ℕ → ℝ) (base : ℕ) (rs : List Record) :
    ReadsRows (writeRows memory base rs) base rs := by
  intro i hi
  exact NLARealMergeMemory.writeList_inside memory base (recordsWords rs) i hi

end NLAFastL1RecordMemory
end
