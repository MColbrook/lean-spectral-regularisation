module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeSetupWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram

def columnSource (source j : ℕ) : ℕ := source+2*j
def rowOutput (rows output j : ℕ) : ℕ := output+2*rows*j

/-- The extra final-column source gap is the existing gather's conservative
span guard. No input/output alias is assumed safe. -/
def Separated (rows cols source output : ℕ) : Prop :=
  output+2*rows*cols≤source ∨ source+2*cols*(rows+1)≤output

structure Inputs (rows cols source output : ℕ) (s : MachineState) : Prop where
  rowCount : s.indices 3200=rows
  columnCount : s.indices 3201=cols
  sourceBase : s.indices 3202=source
  outputBase : s.indices 3203=output

structure Cache (rows cols source output j : ℕ) (s : MachineState) : Prop
    extends Inputs rows cols source output s where
  counter : s.indices 3230=j
  one : s.indices 3231=1
  two : s.indices 3232=2
  inputStride : s.indices 3233=2*cols
  outputStride : s.indices 3234=2*rows
  currentSource : s.indices 3235=columnSource source j
  currentOutput : s.indices 3236=rowOutput rows output j

structure Invariant (rows cols source output : ℕ) (original : MachineState)
    (j : ℕ) (s : MachineState) : Prop extends Cache rows cols source output j s where
  written : ∀ c<j,∀ i<rows,complexWord s.memory (rowOutput rows output c) i=
    complexWord original.memory (columnSource source c) (cols*i)
  memoryFrame : ∀ x,(x<output ∨ output+2*rows*cols≤x) → s.memory x=original.memory x
  indexFrame : ∀ r,3260≤r → s.indices r=original.indices r
  realFrame : ∀ r,1≤r → s.registers r=original.registers r

theorem current_gather_separated (rows cols source output j : ℕ) (hj : j<cols)
    (h : Separated rows cols source output) :
    rowOutput rows output j+2*rows≤columnSource source j ∨
      columnSource source j+2*cols*rows≤rowOutput rows output j := by
  rcases h with h|h
  · left
    have hRow : 2*rows*(j+1)≤2*rows*cols := Nat.mul_le_mul_left (2*rows) (by omega)
    dsimp [rowOutput,columnSource]
    nlinarith only [hRow,h]
  · right
    dsimp [rowOutput,columnSource]
    nlinarith only [h,hj]

theorem source_word_bounds (rows cols source j i : ℕ) (hj : j<cols) (hi : i<rows) :
    source≤columnSource source j+2*(cols*i) ∧
      columnSource source j+2*(cols*i)+1<source+2*rows*cols := by
  have hI := Nat.mul_le_mul_left cols (Nat.succ_le_iff.mpr hi)
  dsimp [columnSource]
  constructor
  · omega
  · nlinarith only [hI,hj]

theorem source_outside_output (rows cols source output j i : ℕ) (hj : j<cols) (hi : i<rows)
    (h : Separated rows cols source output) :
    (columnSource source j+2*(cols*i)<output ∨ output+2*rows*cols≤columnSource source j+2*(cols*i)) ∧
    (columnSource source j+2*(cols*i)+1<output ∨ output+2*rows*cols≤columnSource source j+2*(cols*i)+1) := by
  obtain ⟨hLo,hHi⟩ := source_word_bounds rows cols source j i hj hi
  rcases h with h|h
  · exact ⟨Or.inr (h.trans hLo),Or.inr (by omega)⟩
  · have hEnd : source+2*rows*cols≤output := by nlinarith only [h]
    exact ⟨Or.inl (by omega),Or.inl (hHi.trans_le hEnd)⟩

end NLAOrdinaryRectangularTransposeData
