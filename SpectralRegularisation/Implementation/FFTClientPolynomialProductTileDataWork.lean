module

/- Attributed source port of PolynomialProductTileDataWork; original pinned source SHA256 e3e6dd069487a9092cc8da36463ed9ee9e265b679216ca517773604b09d03f34. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram

structure Layout where
  order : ℕ
  inputCount : ℕ
  rows : ℕ
  cols : ℕ
  keep : ℕ
  rowStart : ℕ
  left : ℕ
  right : ℕ
  output : ℕ
  arena : ℕ

def cells (L : Layout) : ℕ := L.order*L.order
def samples (L : Layout) : ℕ := 2*L.inputCount+1
def tableWords (L : Layout) : ℕ := 2*(cells L*samples L)
def coefficientBase (L : Layout) : ℕ := L.arena+3*tableWords L
def cropBase (L : Layout) : ℕ := coefficientBase L+tableWords L+2*(L.order*samples L+L.keep)
def keepCount (L : Layout) : ℕ := cells L*L.keep
def cropEnd (L : Layout) : ℕ := cropBase L+2*keepCount L
def temporaryEnd (L : Layout) : ℕ := cropEnd L+2*keepCount L

def cropLayout (L : Layout) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.order,sourceRows:=L.order,sourceCols:=L.order,sourceCount:=L.keep,
    outCount:=L.keep,rowStart:=0,colStart:=0,rowStride:=L.order*samples L,
    colStride:=samples L,rowCap:=cells L*samples L,outCols:=L.order,shift:=0,
    source:=coefficientBase L,output:=cropBase L}

def accumulateLayout (L : Layout) : NLAPolynomialTileAccumulateData.Layout :=
  {order:=L.order,rows:=L.rows,cols:=L.cols,count:=L.keep,rowStart:=L.rowStart,
    tile:=cropBase L,output:=L.output,temporary:=cropEnd L}

structure Inputs (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 0=L.order
  count_eq : s.indices 1=L.inputCount
  rows_eq : s.indices 2=L.rows
  cols_eq : s.indices 3=L.cols
  keep_eq : s.indices 4=L.keep
  rowStart_eq : s.indices 5=L.rowStart
  left_eq : s.indices 15=L.left
  right_eq : s.indices 16=L.right
  output_eq : s.indices 17=L.output
  arena_eq : s.indices 18=L.arena

structure Cached (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 14000=L.order
  count_eq : s.indices 14001=L.inputCount
  rows_eq : s.indices 14002=L.rows
  cols_eq : s.indices 14003=L.cols
  keep_eq : s.indices 14004=L.keep
  rowStart_eq : s.indices 14005=L.rowStart
  left_eq : s.indices 14006=L.left
  right_eq : s.indices 14007=L.right
  output_eq : s.indices 14008=L.output
  arena_eq : s.indices 14009=L.arena
  zero_eq : s.indices 14010=0
  one_eq : s.indices 14011=1
  two_eq : s.indices 14012=2
  cells_eq : s.indices 14013=cells L
  samples_eq : s.indices 14014=samples L
  words_eq : s.indices 14016=tableWords L
  coefficientBase_eq : s.indices 14017=coefficientBase L
  cropBase_eq : s.indices 14018=cropBase L
  cropEnd_eq : s.indices 14019=cropEnd L
  twiceCount_eq : s.indices 14021=2*L.inputCount
  three_eq : s.indices 14022=3
  coefficientOffset_eq : s.indices 14023=3*tableWords L
  cropRowStride_eq : s.indices 14024=L.order*samples L
  cropTailCount_eq : s.indices 14025=L.order*samples L+L.keep
  cropTailWords_eq : s.indices 14026=2*(L.order*samples L+L.keep)
  coefficientEnd_eq : s.indices 14027=coefficientBase L+tableWords L
  keepCount_eq : s.indices 14028=keepCount L
  keepWords_eq : s.indices 14029=2*keepCount L
  tableCount_eq : s.indices 14032=cells L*samples L
  temporaryEnd_eq : s.indices 14033=temporaryEnd L

theorem cached_transfer (L : Layout) (s t : MachineState) (hc : Cached L s)
    (hi : ∀ i, 14000 ≤ i → t.indices i=s.indices i) : Cached L t := by
  constructor
  · exact (hi 14000 (by omega)).trans hc.order_eq
  · exact (hi 14001 (by omega)).trans hc.count_eq
  · exact (hi 14002 (by omega)).trans hc.rows_eq
  · exact (hi 14003 (by omega)).trans hc.cols_eq
  · exact (hi 14004 (by omega)).trans hc.keep_eq
  · exact (hi 14005 (by omega)).trans hc.rowStart_eq
  · exact (hi 14006 (by omega)).trans hc.left_eq
  · exact (hi 14007 (by omega)).trans hc.right_eq
  · exact (hi 14008 (by omega)).trans hc.output_eq
  · exact (hi 14009 (by omega)).trans hc.arena_eq
  · exact (hi 14010 (by omega)).trans hc.zero_eq
  · exact (hi 14011 (by omega)).trans hc.one_eq
  · exact (hi 14012 (by omega)).trans hc.two_eq
  · exact (hi 14013 (by omega)).trans hc.cells_eq
  · exact (hi 14014 (by omega)).trans hc.samples_eq
  · exact (hi 14016 (by omega)).trans hc.words_eq
  · exact (hi 14017 (by omega)).trans hc.coefficientBase_eq
  · exact (hi 14018 (by omega)).trans hc.cropBase_eq
  · exact (hi 14019 (by omega)).trans hc.cropEnd_eq
  · exact (hi 14021 (by omega)).trans hc.twiceCount_eq
  · exact (hi 14022 (by omega)).trans hc.three_eq
  · exact (hi 14023 (by omega)).trans hc.coefficientOffset_eq
  · exact (hi 14024 (by omega)).trans hc.cropRowStride_eq
  · exact (hi 14025 (by omega)).trans hc.cropTailCount_eq
  · exact (hi 14026 (by omega)).trans hc.cropTailWords_eq
  · exact (hi 14027 (by omega)).trans hc.coefficientEnd_eq
  · exact (hi 14028 (by omega)).trans hc.keepCount_eq
  · exact (hi 14029 (by omega)).trans hc.keepWords_eq
  · exact (hi 14032 (by omega)).trans hc.tableCount_eq
  · exact (hi 14033 (by omega)).trans hc.temporaryEnd_eq

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (L : Layout) (s : MachineState) (h : Inputs L s) :
    Cached L (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,destination,value,
      h.order_eq,h.count_eq,h.rows_eq,h.cols_eq,h.keep_eq,h.rowStart_eq,
      h.left_eq,h.right_eq,h.output_eq,h.arena_eq,
      cells,samples,tableWords,coefficientBase,cropBase,keepCount,cropEnd,temporaryEnd]

theorem coefficientBase_agrees (L : Layout) :
    coefficientBase L=NLAFFTClientPolynomialMatrixCoefficientData.coefficientBase L.arena L.order L.inputCount := by
  simp [coefficientBase,tableWords,cells,samples,NLAFFTClientPolynomialMatrixCoefficientData.coefficientBase,
    NLAFFTClientPolynomialMatrixCoefficientData.productBase,NLAFFTClientPolynomialMatrixCoefficientData.rightBase,
    NLAFFTClientPolynomialMatrixCoefficientData.leftBase,NLAFFTClientPolynomialMatrixCoefficientData.tableWords,
    NLAFFTClientPolynomialMatrixCoefficientData.samples]
  omega

theorem crop_before (L : Layout) :
    (cropLayout L).source+2*((cropLayout L).sourceRows*(cropLayout L).rowStride+
      (cropLayout L).sourceCols*(cropLayout L).colStride+(cropLayout L).sourceCount) ≤
        (cropLayout L).output := by
  dsimp only [cropLayout,cropBase,tableWords,cells]
  nlinarith

theorem tile_before (L : Layout)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    (accumulateLayout L).output+2*((accumulateLayout L).rows*
      NLAPolynomialTileAccumulateData.rowStride (accumulateLayout L)+
      (accumulateLayout L).cols*(accumulateLayout L).count+(accumulateLayout L).count) ≤
        (accumulateLayout L).temporary := by
  change _ ≤ cropEnd L
  apply hBefore.trans
  dsimp only [cropEnd,cropBase,coefficientBase]
  omega

theorem tile_separate (L : Layout) :
    (accumulateLayout L).tile+2*NLAPolynomialTileAccumulateData.temporaryCount (accumulateLayout L) ≤
      (accumulateLayout L).temporary := by
  change cropBase L+2*((L.order*L.order)*L.keep) ≤ cropEnd L
  rfl

end NLAFFTClientPolynomialProductTileData
