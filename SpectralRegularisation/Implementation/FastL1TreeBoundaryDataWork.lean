module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Static node fields: explicit nonempty flag, maximum sorted y-key and
its original-label cast. Unused key/label words of an empty node remain
arbitrary. The dynamic top-two fields begin at offset3. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeBoundaryData
open NLAFastL1Record

def Boundary (memory : ℕ → ℝ) (base : ℕ) : Option Record → Prop
  | none => memory base=0
  | some r => memory base=1 ∧ memory (base+1)=key r ∧ memory (base+2)=label r

def preferRight (left right : Option Record) : Option Record :=
  match right with | none => left | some r => some r

def put (memory : ℕ → ℝ) (base : ℕ) (flag key label : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update memory base flag) (base+1) key) (base+2) label

theorem put_some (memory : ℕ → ℝ) (base : ℕ) (r : Record) :
    Boundary (put memory base 1 (key r) (label r)) base (some r) := by
  simp [Boundary,put,Function.update_apply]

theorem put_none (memory : ℕ → ℝ) (base : ℕ) (key label : ℝ) :
    Boundary (put memory base 0 key label) base none := by
  simp [Boundary,put,Function.update_apply]

theorem put_copy (memory : ℕ → ℝ) (destination source : ℕ) (r : Option Record)
    (h : Boundary memory source r) :
    Boundary (put memory destination (memory source) (memory (source+1)) (memory (source+2)))
      destination r := by
  cases r with
  | none =>
    have hZero : memory source=0:=h
    simpa only [hZero] using put_none memory destination (memory (source+1)) (memory (source+2))
  | some r => simpa only [Boundary,h.1,h.2.1,h.2.2] using put_some memory destination r

theorem put_outside (memory : ℕ → ℝ) (base : ℕ) (flag key label : ℝ) (a : ℕ)
    (ha : a<base ∨ base+3 ≤ a) : put memory base flag key label a=memory a := by
  have h0 : a≠base:=by omega
  have h1 : a≠base+1:=by omega
  have h2 : a≠base+2:=by omega
  simp only [put,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]

end NLAFastL1TreeBoundaryData
end
