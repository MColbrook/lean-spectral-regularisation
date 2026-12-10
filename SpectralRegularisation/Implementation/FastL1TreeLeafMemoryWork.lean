module

public import SpectralRegularisation.Implementation.FastL1TreeBoundaryDataWork
public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork

@[expose] public section

/-! Functional heap effect of valid-leaf initialization at stride9. The
actual loop is proved against this function; it is never a runtime input
or opcode. Ordinary flattened-span preservation reuses RealMergeMemory. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafMemory
open NLAFastL1Record NLAFastL1RecordMemory NLAFastL1TreeBoundaryData

def writeLeaves (memory : ℕ → ℝ) (base : ℕ) : List Record → ℕ → ℝ
  | [] => memory
  | r::rs => writeLeaves (put memory base 1 (key r) (label r)) (base+9) rs

theorem put_eq_writeList (memory : ℕ → ℝ) (base : ℕ) (flag key label : ℝ) :
    put memory base flag key label=NLARealMergeMemory.writeList memory base [flag,key,label] := by
  simp [put,NLARealMergeMemory.writeList,Nat.add_assoc]

theorem reads_put (memory : ℕ → ℝ) (source destination : ℕ) (xs : List Record)
    (flag key label : ℝ) (hRead : ReadsRows memory source xs)
    (hSep : destination+3 ≤ source ∨ source+3*xs.length ≤ destination) :
    ReadsRows (put memory destination flag key label) source xs := by
  rw [put_eq_writeList]
  exact NLARealMergeMemory.reads_writeList memory source destination (recordsWords xs) [flag,key,label]
    hRead (by simpa only [recordsWords_length,List.length_cons,List.length_nil] using hSep)

theorem writeLeaves_outside (memory : ℕ → ℝ) (base : ℕ) (xs : List Record) (a : ℕ)
    (ha : a<base ∨ base+9*xs.length ≤ a) : writeLeaves memory base xs a=memory a := by
  induction xs generalizing memory base with
  | nil => rfl
  | cons r rs ih =>
    change writeLeaves (put memory base 1 (key r) (label r)) (base+9) rs a=memory a
    rw [ih _ _ (by simp only [List.length_cons] at ha;omega)]
    exact put_outside _ _ _ _ _ a (by simp only [List.length_cons] at ha;omega)

theorem reads_writeLeaves (memory : ℕ → ℝ) (source destination : ℕ) (xs ys : List Record)
    (hRead : ReadsRows memory source xs)
    (hSep : destination+9*ys.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ReadsRows (writeLeaves memory destination ys) source xs := by
  intro i hi
  have hi' : i<3*xs.length:=by simpa only [recordsWords_length] using hi
  rw [writeLeaves_outside _ _ _ (source+i) (by omega)]
  exact hRead i hi

theorem boundary_writeLeaves (memory : ℕ → ℝ) (source destination : ℕ) (xs : List Record)
    (a : Option Record) (hRead : Boundary memory source a)
    (hSep : destination+9*xs.length ≤ source ∨ source+3 ≤ destination) :
    Boundary (writeLeaves memory destination xs) source a := by
  cases a with
  | none =>
    change writeLeaves memory destination xs source=0
    rw [writeLeaves_outside _ _ _ source (by omega)]
    exact hRead
  | some r =>
    change writeLeaves memory destination xs source=1 ∧
      writeLeaves memory destination xs (source+1)=key r ∧
      writeLeaves memory destination xs (source+2)=label r
    rw [writeLeaves_outside _ _ _ source (by omega),
      writeLeaves_outside _ _ _ (source+1) (by omega),
      writeLeaves_outside _ _ _ (source+2) (by omega)]
    exact hRead

theorem writeLeaves_head (memory : ℕ → ℝ) (base : ℕ) (r : Record) (rs : List Record) :
    Boundary (writeLeaves memory base (r::rs)) base (some r) := by
  exact boundary_writeLeaves (put memory base 1 (key r) (label r)) base (base+9) rs
    (some r) (put_some _ _ _) (Or.inr (by omega))

theorem writeLeaves_nth (memory : ℕ → ℝ) (base : ℕ) (xs : List Record) (j : ℕ)
    (hj : j<xs.length) :
    Boundary (writeLeaves memory base xs) (base+9*j) (some (xs.getD j (mkRecord 0 0 0))) := by
  induction xs generalizing memory base j with
  | nil => simp only [List.length_nil] at hj;omega
  | cons r rs ih =>
    cases j with
    | zero => simpa using writeLeaves_head memory base r rs
    | succ j =>
      have h:=ih (put memory base 1 (key r) (label r)) (base+9) j (by simpa using hj)
      simpa [writeLeaves,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem writeLeaves_gap (memory : ℕ → ℝ) (base : ℕ) (xs : List Record) (j offset : ℕ)
    (hLow : 3 ≤ offset) (hHigh : offset<9) :
    writeLeaves memory base xs (base+9*j+offset)=memory (base+9*j+offset) := by
  induction xs generalizing memory base j with
  | nil => rfl
  | cons r rs ih =>
    change writeLeaves (put memory base 1 (key r) (label r)) (base+9) rs (base+9*j+offset)=_
    cases j with
    | zero =>
      rw [writeLeaves_outside _ _ _ (base+9*0+offset) (Or.inl (by omega))]
      exact put_outside _ _ _ _ _ _ (Or.inr (by omega))
    | succ j =>
      have hAddress : base+9*(j+1)+offset=(base+9)+9*j+offset:=by omega
      rw [hAddress,ih]
      exact put_outside _ _ _ _ _ _ (Or.inr (by omega))

end NLAFastL1TreeLeafMemory
end
