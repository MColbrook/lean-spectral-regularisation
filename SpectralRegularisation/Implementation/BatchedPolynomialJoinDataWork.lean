module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABatchedPolynomialJoinProgram

structure Layout where
  rows : ℕ
  cols : ℕ
  inputCount : ℕ
  outputCount : ℕ
  step : ℕ
  shift : ℕ
  source : ℕ
  output : ℕ

def inputCells (L : Layout) : ℕ := L.rows*L.cols
def inputCoefficients (L : Layout) : ℕ := inputCells L*L.inputCount
def inputWords (L : Layout) : ℕ := 2*inputCoefficients L
def outputCoefficients (L : Layout) : ℕ := L.cols*L.outputCount
def outputWords (L : Layout) : ℕ := 2*outputCoefficients L
def outputEnd (L : Layout) : ℕ := L.output+outputWords L
def offset (L : Layout) (row : ℕ) : ℕ := L.shift+row*L.step
def addCount (L : Layout) (row : ℕ) : ℕ := min L.inputCount (L.outputCount-offset L row)
def sourcePointer (L : Layout) (row col : ℕ) : ℕ := L.source+2*((row*L.cols+col)*L.inputCount)
def destinationPointer (L : Layout) (row col : ℕ) : ℕ := L.output+2*(col*L.outputCount+offset L row)

structure Inputs (L : Layout) (s : MachineState) : Prop where
  rows_eq : s.indices 0=L.rows
  cols_eq : s.indices 1=L.cols
  inputCount_eq : s.indices 2=L.inputCount
  outputCount_eq : s.indices 3=L.outputCount
  step_eq : s.indices 4=L.step
  shift_eq : s.indices 5=L.shift
  source_eq : s.indices 15=L.source
  output_eq : s.indices 16=L.output

structure Params (L : Layout) (s : MachineState) : Prop where
  rows_eq : s.indices 16500=L.rows
  cols_eq : s.indices 16501=L.cols
  inputCount_eq : s.indices 16502=L.inputCount
  outputCount_eq : s.indices 16503=L.outputCount
  step_eq : s.indices 16504=L.step
  shift_eq : s.indices 16505=L.shift
  source_eq : s.indices 16506=L.source
  output_eq : s.indices 16507=L.output
  zero_eq : s.indices 16508=0
  one_eq : s.indices 16509=1
  two_eq : s.indices 16510=2
  sourceStride_eq : s.indices 16511=2*L.inputCount
  outputStride_eq : s.indices 16512=2*L.outputCount
  inputCells_eq : s.indices 16513=inputCells L
  inputCoefficients_eq : s.indices 16514=inputCoefficients L
  inputWords_eq : s.indices 16515=inputWords L
  outputWords_eq : s.indices 16516=outputWords L
  outputEnd_eq : s.indices 16517=outputEnd L
  outputCoefficients_eq : s.indices 16518=outputCoefficients L

structure OuterPointers (L : Layout) (row : ℕ) (s : MachineState) : Prop where
  row_eq : s.indices 16600=row
  offset_eq : s.indices 16602=offset L row
  source_eq : s.indices 16603=sourcePointer L row 0

structure Pointers (L : Layout) (row col : ℕ) (s : MachineState) : Prop where
  row_eq : s.indices 16600=row
  col_eq : s.indices 16601=col
  offset_eq : s.indices 16602=offset L row
  source_eq : s.indices 16603=sourcePointer L row col
  destination_eq : s.indices 16604=destinationPointer L row col
  count_eq : s.indices 16522=addCount L row

def paramSlot (i : ℕ) : Prop := 16500 ≤ i ∧ i ≤ 16518

theorem params_transfer (L : Layout) (s t : MachineState) (hc : Params L s)
    (hi : ∀ i, paramSlot i → t.indices i=s.indices i) : Params L t := by
  constructor
  · exact (hi 16500 (by simp [paramSlot])).trans hc.rows_eq
  · exact (hi 16501 (by simp [paramSlot])).trans hc.cols_eq
  · exact (hi 16502 (by simp [paramSlot])).trans hc.inputCount_eq
  · exact (hi 16503 (by simp [paramSlot])).trans hc.outputCount_eq
  · exact (hi 16504 (by simp [paramSlot])).trans hc.step_eq
  · exact (hi 16505 (by simp [paramSlot])).trans hc.shift_eq
  · exact (hi 16506 (by simp [paramSlot])).trans hc.source_eq
  · exact (hi 16507 (by simp [paramSlot])).trans hc.output_eq
  · exact (hi 16508 (by simp [paramSlot])).trans hc.zero_eq
  · exact (hi 16509 (by simp [paramSlot])).trans hc.one_eq
  · exact (hi 16510 (by simp [paramSlot])).trans hc.two_eq
  · exact (hi 16511 (by simp [paramSlot])).trans hc.sourceStride_eq
  · exact (hi 16512 (by simp [paramSlot])).trans hc.outputStride_eq
  · exact (hi 16513 (by simp [paramSlot])).trans hc.inputCells_eq
  · exact (hi 16514 (by simp [paramSlot])).trans hc.inputCoefficients_eq
  · exact (hi 16515 (by simp [paramSlot])).trans hc.inputWords_eq
  · exact (hi 16516 (by simp [paramSlot])).trans hc.outputWords_eq
  · exact (hi 16517 (by simp [paramSlot])).trans hc.outputEnd_eq
  · exact (hi 16518 (by simp [paramSlot])).trans hc.outputCoefficients_eq

theorem setup_params (L : Layout) (s : MachineState) (h : Inputs L s) :
    Params L (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
    h.rows_eq,h.cols_eq,h.inputCount_eq,h.outputCount_eq,h.step_eq,h.shift_eq,h.source_eq,h.output_eq,
    inputCells,inputCoefficients,inputWords,outputCoefficients,outputWords,outputEnd]

theorem setup_outer (L : Layout) (s : MachineState) (h : Inputs L s) :
    OuterPointers L 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
    h.rows_eq,h.cols_eq,h.inputCount_eq,h.outputCount_eq,h.step_eq,h.shift_eq,h.source_eq,h.output_eq,
    offset,sourcePointer]

theorem count_bounds (L : Layout) (row : ℕ) :
    addCount L row ≤ L.inputCount ∧ addCount L row ≤ L.outputCount-offset L row :=
  ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

theorem count_by_subtraction (L : Layout) (row : ℕ) :
    L.inputCount-(L.inputCount-(L.outputCount-offset L row))=addCount L row := by
  dsimp only [addCount]
  omega

theorem source_cell_before (L : Layout) (row col : ℕ) (hr : row<L.rows) (hc : col<L.cols) :
    sourcePointer L row col+2*addCount L row ≤ L.source+inputWords L := by
  have hm:=Nat.mul_le_mul_right L.cols (show row+1 ≤ L.rows by omega)
  have hCell : row*L.cols+col+1 ≤ L.rows*L.cols := by nlinarith only [hm,hc]
  have hn:=Nat.mul_le_mul_right L.inputCount hCell
  have hCount:=(count_bounds L row).1
  dsimp only [sourcePointer,inputWords,inputCoefficients,inputCells]
  nlinarith only [hn,hCount]

theorem destination_after (L : Layout) (row col : ℕ) : L.output ≤ destinationPointer L row col := by
  dsimp only [destinationPointer]
  omega

theorem destination_cell_before (L : Layout) (row col : ℕ) (hc : col<L.cols)
    (hPositive : 0<addCount L row) :
    destinationPointer L row col+2*addCount L row ≤ outputEnd L := by
  have hCount:=(count_bounds L row).2
  have hOffset : offset L row ≤ L.outputCount := by omega
  have hTotal : offset L row+addCount L row ≤ L.outputCount := by omega
  have hm:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.cols by omega)
  dsimp only [destinationPointer,outputEnd,outputWords,outputCoefficients]
  nlinarith only [hTotal,hm]

end NLABatchedPolynomialJoinData

