module

public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork

@[expose] public section

/-! Exact record model for paired arbitrary source words. Nat-cast
original labels are retained in both compile-time layouts. Std range'
cons and range conversion facts identify the loop's emitted sequence. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateMath
open NLAFastL1Record

def recordFor (xOrder : Bool) (x y originalLabel : ℝ) : Record:=
  mkRecord (if xOrder then -x else -y) originalLabel (if xOrder then y else x)

def makeRecord (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) : Record:=
  recordFor xOrder (sx*memory (source+2*j)) (sy*memory (source+2*j+1)) (j:ℝ)

def rowsFrom (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (start : ℕ) : ℕ → List Record
  | 0=>[]
  | remaining+1=>makeRecord xOrder memory source sx sy start::rowsFrom xOrder memory source sx sy (start+1) remaining

theorem recordFor_label (xOrder : Bool) (x y originalLabel : ℝ) :
    label (recordFor xOrder x y originalLabel)=originalLabel := rfl

theorem makeRecord_label (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ) :
    label (makeRecord xOrder memory source sx sy j)=(j:ℝ) := rfl

theorem rowsFrom_length (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (start remaining : ℕ) :
    (rowsFrom xOrder memory source sx sy start remaining).length=remaining := by
  induction remaining generalizing start with
  | zero=>rfl
  | succ remaining ih=>simp [rowsFrom,ih]

theorem rowsFrom_eq_rangeFrom (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (start remaining : ℕ) :
    rowsFrom xOrder memory source sx sy start remaining=
      (List.range' start remaining).map (makeRecord xOrder memory source sx sy) := by
  induction remaining generalizing start with
  | zero=>rfl
  | succ remaining ih=>simp [rowsFrom,List.range'_succ,ih]

theorem rowsFrom_zero_range (xOrder : Bool) (memory : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (n : ℕ) :
    rowsFrom xOrder memory source sx sy 0 n=(List.range n).map (makeRecord xOrder memory source sx sy) := by
  rw [rowsFrom_eq_rangeFrom,List.range_eq_range']

theorem makeRecord_congr (xOrder : Bool) (old new : ℕ → ℝ) (source : ℕ) (sx sy : ℝ) (j : ℕ)
    (hX : new (source+2*j)=old (source+2*j)) (hY : new (source+2*j+1)=old (source+2*j+1)) :
    makeRecord xOrder new source sx sy j=makeRecord xOrder old source sx sy j := by
  simp only [makeRecord,hX,hY]

end NLAFastL1RecordGenerateMath
end
