module

public import SpectralRegularisation.Implementation.RealMergeMemoryWork
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Three REAL words per sortable point record: comparison key, original
label, and the other coordinate. The exact lexicographic order reuses
Mathlib's product order; it introduces no custom order axiom/instance. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Record

@[reducible]
def Record : Type := Lex (ℝ × Lex (ℝ × ℝ))

def mkRecord (key label payload : ℝ) : Record := toLex (key,toLex (label,payload))

def key (r : Record) : ℝ := (ofLex r).1

def label (r : Record) : ℝ := (ofLex (ofLex r).2).1

def payload (r : Record) : ℝ := (ofLex (ofLex r).2).2

def words (r : Record) : List ℝ := [key r,label r,payload r]

def recordsWords (rs : List Record) : List ℝ := rs.flatMap words

def readRecord (memory : ℕ → ℝ) (base i : ℕ) : Record :=
  mkRecord (memory (base+3*i)) (memory (base+3*i+1)) (memory (base+3*i+2))

def Reads (memory : ℕ → ℝ) (base : ℕ) (rs : List Record) : Prop :=
  ∀ i : Fin rs.length,readRecord memory base i=rs.get i

theorem key_mk (x l y : ℝ) : key (mkRecord x l y)=x := rfl

theorem label_mk (x l y : ℝ) : label (mkRecord x l y)=l := rfl

theorem payload_mk (x l y : ℝ) : payload (mkRecord x l y)=y := rfl

theorem record_eta (r : Record) : mkRecord (key r) (label r) (payload r)=r := rfl

theorem record_ext (a b : Record) (hx : key a=key b) (hl : label a=label b) (hy : payload a=payload b) :
    a=b := by
  rw [←record_eta a,←record_eta b,hx,hl,hy]

theorem le_iff (a b : Record) :
    a ≤ b ↔ key a<key b ∨ key a=key b ∧
      (label a<label b ∨ label a=label b ∧ payload a ≤ payload b) := by
  rw [Prod.Lex.le_iff,Prod.Lex.le_iff]
  rfl

theorem key_mono (a b : Record) (h : a ≤ b) : key a ≤ key b:=Prod.Lex.monotone_fst a b h

theorem words_length (r : Record) : (words r).length=3 := rfl

theorem recordsWords_length (rs : List Record) : (recordsWords rs).length=3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [recordsWords,List.flatMap_cons,List.length_append,words_length,List.length_cons] at *
    omega

theorem read_key (memory : ℕ → ℝ) (base i : ℕ) : key (readRecord memory base i)=memory (base+3*i) := rfl

theorem read_label (memory : ℕ → ℝ) (base i : ℕ) : label (readRecord memory base i)=memory (base+3*i+1) := rfl

theorem read_payload (memory : ℕ → ℝ) (base i : ℕ) : payload (readRecord memory base i)=memory (base+3*i+2) := rfl

theorem read_congr (old new : ℕ → ℝ) (base i : ℕ)
    (h0 : new (base+3*i)=old (base+3*i))
    (h1 : new (base+3*i+1)=old (base+3*i+1))
    (h2 : new (base+3*i+2)=old (base+3*i+2)) :
    readRecord new base i=readRecord old base i := by
  simp only [readRecord,h0,h1,h2]

end NLAFastL1Record
end
