module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram

/-- Only ordinary runtime dimensions, strides and addresses; no output,
prepared polynomial, branch flag, execution or cost is stored here. -/
structure Layout where
  outRows : ℕ
  sourceRows : ℕ
  sourceCols : ℕ
  sourceCount : ℕ
  outCount : ℕ
  rowStart : ℕ
  colStart : ℕ
  rowStride : ℕ
  colStride : ℕ
  rowCap : ℕ
  outCols : ℕ
  shift : ℕ
  source : ℕ
  output : ℕ

structure Inputs (L : Layout) (s : MachineState) : Prop where
  outRows : s.indices 0=L.outRows
  sourceRows : s.indices 1=L.sourceRows
  sourceCols : s.indices 2=L.sourceCols
  sourceCount : s.indices 3=L.sourceCount
  outCount : s.indices 4=L.outCount
  rowStart : s.indices 5=L.rowStart
  colStart : s.indices 6=L.colStart
  rowStride : s.indices 7=L.rowStride
  colStride : s.indices 8=L.colStride
  rowCap : s.indices 9=L.rowCap
  outCols : s.indices 10=L.outCols
  shift : s.indices 11=L.shift
  source : s.indices 15=L.source
  output : s.indices 16=L.output

structure Params (L : Layout) (s : MachineState) : Prop where
  outRows : s.indices 12700=L.outRows
  sourceRows : s.indices 12701=L.sourceRows
  sourceCols : s.indices 12702=L.sourceCols
  sourceCount : s.indices 12703=L.sourceCount
  outCount : s.indices 12704=L.outCount
  rowStart : s.indices 12705=L.rowStart
  colStart : s.indices 12706=L.colStart
  rowStride : s.indices 12709=L.rowStride
  colStride : s.indices 12710=L.colStride
  rowCap : s.indices 12731=L.rowCap
  outCols : s.indices 12735=L.outCols
  shift : s.indices 12736=L.shift
  source : s.indices 12707=L.source
  output : s.indices 12708=L.output
  zero : s.indices 12719=0
  one : s.indices 12720=1
  two : s.indices 12721=2
  sourceWords : s.indices 12722=2*L.sourceCount
  outputWords : s.indices 12723=2*L.outCount
  rowStep : s.indices 12724=2*L.rowStride
  colStep : s.indices 12725=2*L.colStride
  entries : s.indices 12726=L.outRows*L.outCols
  shiftWords : s.indices 12737=2*L.shift

def rowBase (L : Layout) (row : ℕ) : ℕ :=
  L.source+(L.rowStart+row)*(2*L.rowStride)+L.colStart*(2*L.colStride)

def sourceCursor (L : Layout) (row col : ℕ) : ℕ := rowBase L row+col*(2*L.colStride)

def outputCursor (L : Layout) (done : ℕ) : ℕ := L.output+done*(2*L.outCount)

structure Pointers (L : Layout) (done row col : ℕ) (s : MachineState) : Prop where
  counter : s.indices 12711=done
  rowCounter : s.indices 12712=row
  colCounter : s.indices 12713=col
  absoluteRow : s.indices 12714=L.rowStart+row
  absoluteCol : s.indices 12715=L.colStart+col
  rowBase : s.indices 12716=NLABatchedPolynomialWindowData.rowBase L row
  sourceCursor : s.indices 12717=NLABatchedPolynomialWindowData.sourceCursor L row col
  outputCursor : s.indices 12718=NLABatchedPolynomialWindowData.outputCursor L done

structure Cached (L : Layout) (done row col : ℕ) (s : MachineState) : Prop where
  params : Params L s
  pointers : Pointers L done row col s

def paramSlot (i : ℕ) : Prop :=
  (12700 ≤ i ∧ i ≤ 12710) ∨ (12719 ≤ i ∧ i ≤ 12726) ∨ i=12731 ∨ (12735 ≤ i ∧ i ≤ 12737)

theorem paramSlot_lower (i : ℕ) (hi : paramSlot i) : 12700 ≤ i := by
  dsimp only [paramSlot] at hi
  omega

theorem params_transfer (L : Layout) (s t : MachineState) (hc : Params L s)
    (hi : ∀ i, paramSlot i → t.indices i=s.indices i) : Params L t := by
  constructor
  · exact (hi 12700 (by simp [paramSlot])).trans hc.outRows
  · exact (hi 12701 (by simp [paramSlot])).trans hc.sourceRows
  · exact (hi 12702 (by simp [paramSlot])).trans hc.sourceCols
  · exact (hi 12703 (by simp [paramSlot])).trans hc.sourceCount
  · exact (hi 12704 (by simp [paramSlot])).trans hc.outCount
  · exact (hi 12705 (by simp [paramSlot])).trans hc.rowStart
  · exact (hi 12706 (by simp [paramSlot])).trans hc.colStart
  · exact (hi 12709 (by simp [paramSlot])).trans hc.rowStride
  · exact (hi 12710 (by simp [paramSlot])).trans hc.colStride
  · exact (hi 12731 (by simp [paramSlot])).trans hc.rowCap
  · exact (hi 12735 (by simp [paramSlot])).trans hc.outCols
  · exact (hi 12736 (by simp [paramSlot])).trans hc.shift
  · exact (hi 12707 (by simp [paramSlot])).trans hc.source
  · exact (hi 12708 (by simp [paramSlot])).trans hc.output
  · exact (hi 12719 (by simp [paramSlot])).trans hc.zero
  · exact (hi 12720 (by simp [paramSlot])).trans hc.one
  · exact (hi 12721 (by simp [paramSlot])).trans hc.two
  · exact (hi 12722 (by simp [paramSlot])).trans hc.sourceWords
  · exact (hi 12723 (by simp [paramSlot])).trans hc.outputWords
  · exact (hi 12724 (by simp [paramSlot])).trans hc.rowStep
  · exact (hi 12725 (by simp [paramSlot])).trans hc.colStep
  · exact (hi 12726 (by simp [paramSlot])).trans hc.entries
  · exact (hi 12737 (by simp [paramSlot])).trans hc.shiftWords

def available (L : Layout) (row : ℕ) : ℕ :=
  min L.sourceCount (L.rowCap-(L.rowStart+row)*L.rowStride)

def expectedWord (L : Layout) (memory : ℕ → ℝ) (row col offset : ℕ) : ℝ :=
  if L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols ∧
      2*L.shift ≤ offset ∧ offset < 2*L.shift+2*available L row then
    memory (sourceCursor L row col+(offset-2*L.shift))
  else 0

def Completed (L : Layout) (memory initial : ℕ → ℝ) (done : ℕ) : Prop :=
  ∀ entry < done, ∀ offset < 2*L.outCount,
    memory (outputCursor L entry+offset)=expectedWord L initial (entry/L.outCols) (entry%L.outCols) offset

end NLABatchedPolynomialWindowData
