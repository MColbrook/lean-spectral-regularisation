module

public import SpectralRegularisation.Implementation.FastL1TopTwoMathWork

@[expose] public section

/-! Ordinary heap representation of two optional original labels. Empty
entries constrain only their zero flag, so arbitrary unused value/label
words are accepted. No universal finite infinity sentinel is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCellData

def Entry (memory : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) : Option ℕ → Prop
  | none => memory base=0
  | some i => memory base=1 ∧ memory (base+1)=f i ∧ memory (base+2)=(i:ℝ)

def Cell (memory : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) (first second : Option ℕ) : Prop :=
  Entry memory (base+3) f first ∧ Entry memory (base+6) f second

def putEmpty (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update (Function.update memory
    (base+3) 1) (base+4) value) (base+5) label) (base+6) 0

def putPromote (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update (Function.update (Function.update memory
    (base+7) (memory (base+4))) (base+8) (memory (base+5)))
    (base+6) 1) (base+4) value) (base+5) label

def putSecond (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update memory (base+6) 1)
    (base+7) value) (base+8) label

theorem empty_correct (memory : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    Cell (putEmpty memory base (f j) (j:ℝ)) base f (some j) none := by
  simp [Cell,Entry,putEmpty,Function.update_apply,Nat.add_assoc]

theorem promote_correct (memory : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) (i j : ℕ)
    (second : Option ℕ) (h : Cell memory base f (some i) second) :
    Cell (putPromote memory base (f j) (j:ℝ)) base f (some j) (some i) := by
  have hFirst : memory (base+3)=1 ∧ memory (base+4)=f i ∧ memory (base+5)=(i:ℝ):=by
    simpa only [Cell,Entry,Nat.add_assoc] using h.1
  simpa [Cell,Entry,putPromote,Function.update_apply,Nat.add_assoc] using hFirst

theorem second_correct (memory : ℕ → ℝ) (base : ℕ) (f : ℕ → ℝ) (j : ℕ)
    (first second : Option ℕ) (h : Cell memory base f first second) :
    Cell (putSecond memory base (f j) (j:ℝ)) base f first (some j) := by
  cases first with
  | none =>
    have hFirst : memory (base+3)=0:=h.1
    simpa [Cell,Entry,putSecond,Function.update_apply,Nat.add_assoc] using hFirst
  | some i =>
    have hFirst : memory (base+3)=1 ∧ memory (base+4)=f i ∧ memory (base+5)=(i:ℝ):=by
      simpa only [Entry,Nat.add_assoc] using h.1
    simpa [Cell,Entry,putSecond,Function.update_apply,Nat.add_assoc] using hFirst

theorem empty_outside (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) (a : ℕ)
    (ha : a<base+3 ∨ base+9 ≤ a) : putEmpty memory base value label a=memory a := by
  have h3 : a≠base+3:=by omega
  have h4 : a≠base+4:=by omega
  have h5 : a≠base+5:=by omega
  have h6 : a≠base+6:=by omega
  simp only [putEmpty,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne h5,Function.update_of_ne h6]

theorem promote_outside (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) (a : ℕ)
    (ha : a<base+3 ∨ base+9 ≤ a) : putPromote memory base value label a=memory a := by
  have h4 : a≠base+4:=by omega
  have h5 : a≠base+5:=by omega
  have h6 : a≠base+6:=by omega
  have h7 : a≠base+7:=by omega
  have h8 : a≠base+8:=by omega
  simp only [putPromote,Function.update_of_ne h4,Function.update_of_ne h5,
    Function.update_of_ne h6,Function.update_of_ne h7,Function.update_of_ne h8]

theorem second_outside (memory : ℕ → ℝ) (base : ℕ) (value label : ℝ) (a : ℕ)
    (ha : a<base+3 ∨ base+9 ≤ a) : putSecond memory base value label a=memory a := by
  have h6 : a≠base+6:=by omega
  have h7 : a≠base+7:=by omega
  have h8 : a≠base+8:=by omega
  simp only [putSecond,Function.update_of_ne h6,Function.update_of_ne h7,Function.update_of_ne h8]

end NLAFastL1TopTwoCellData
end
