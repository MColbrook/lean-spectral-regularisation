module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram

structure Layout where
  order : ℕ
  rows : ℕ
  cols : ℕ
  count : ℕ
  rowStart : ℕ
  tile : ℕ
  output : ℕ
  temporary : ℕ

def copiedRows (L : Layout) : ℕ := min L.order (L.rows-L.rowStart)
def rowStride (L : Layout) : ℕ := L.cols*L.count
def temporaryCount (L : Layout) : ℕ := (L.order*L.order)*L.count
def temporaryEnd (L : Layout) : ℕ := L.temporary+2*temporaryCount L
def destinationStart (L : Layout) : ℕ := L.output+2*(L.rowStart*rowStride L)

def windowLayout (L : Layout) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.order,sourceRows:=L.rows,sourceCols:=L.cols,sourceCount:=L.count,
    outCount:=L.count,rowStart:=L.rowStart,colStart:=0,rowStride:=rowStride L,
    colStride:=L.count,rowCap:=L.rows*rowStride L,outCols:=L.order,shift:=0,
    source:=L.output,output:=L.temporary}

structure Inputs (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 0=L.order
  rows_eq : s.indices 1=L.rows
  cols_eq : s.indices 2=L.cols
  count_eq : s.indices 3=L.count
  rowStart_eq : s.indices 4=L.rowStart
  tile_eq : s.indices 15=L.tile
  output_eq : s.indices 16=L.output
  temporary_eq : s.indices 17=L.temporary

structure Cached (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 13400=L.order
  rows_eq : s.indices 13401=L.rows
  cols_eq : s.indices 13402=L.cols
  count_eq : s.indices 13403=L.count
  rowStart_eq : s.indices 13404=L.rowStart
  tile_eq : s.indices 13405=L.tile
  output_eq : s.indices 13406=L.output
  temporary_eq : s.indices 13407=L.temporary
  zero_eq : s.indices 13408=0
  one_eq : s.indices 13409=1
  two_eq : s.indices 13410=2
  rowStride_eq : s.indices 13411=rowStride L
  rowCap_eq : s.indices 13412=L.rows*rowStride L
  entries_eq : s.indices 13413=L.order*L.order
  countTotal_eq : s.indices 13414=temporaryCount L
  temporaryWords_eq : s.indices 13415=2*temporaryCount L
  temporaryEnd_eq : s.indices 13416=temporaryEnd L
  rowAvailability_eq : s.indices 13417=L.rows-L.rowStart
  rowShortage_eq : s.indices 13418=L.order-(L.rows-L.rowStart)
  copiedRows_eq : s.indices 13419=copiedRows L
  sourceStride_eq : s.indices 13421=L.order*L.count
  destinationOffset_eq : s.indices 13422=L.rowStart*rowStride L
  destinationWords_eq : s.indices 13423=2*(L.rowStart*rowStride L)
  destinationStart_eq : s.indices 13424=destinationStart L

theorem cached_transfer (L : Layout) (s t : MachineState) (hc : Cached L s)
    (hi : ∀ i, 13400 ≤ i → t.indices i=s.indices i) : Cached L t := by
  constructor
  · exact (hi 13400 (by omega)).trans hc.order_eq
  · exact (hi 13401 (by omega)).trans hc.rows_eq
  · exact (hi 13402 (by omega)).trans hc.cols_eq
  · exact (hi 13403 (by omega)).trans hc.count_eq
  · exact (hi 13404 (by omega)).trans hc.rowStart_eq
  · exact (hi 13405 (by omega)).trans hc.tile_eq
  · exact (hi 13406 (by omega)).trans hc.output_eq
  · exact (hi 13407 (by omega)).trans hc.temporary_eq
  · exact (hi 13408 (by omega)).trans hc.zero_eq
  · exact (hi 13409 (by omega)).trans hc.one_eq
  · exact (hi 13410 (by omega)).trans hc.two_eq
  · exact (hi 13411 (by omega)).trans hc.rowStride_eq
  · exact (hi 13412 (by omega)).trans hc.rowCap_eq
  · exact (hi 13413 (by omega)).trans hc.entries_eq
  · exact (hi 13414 (by omega)).trans hc.countTotal_eq
  · exact (hi 13415 (by omega)).trans hc.temporaryWords_eq
  · exact (hi 13416 (by omega)).trans hc.temporaryEnd_eq
  · exact (hi 13417 (by omega)).trans hc.rowAvailability_eq
  · exact (hi 13418 (by omega)).trans hc.rowShortage_eq
  · exact (hi 13419 (by omega)).trans hc.copiedRows_eq
  · exact (hi 13421 (by omega)).trans hc.sourceStride_eq
  · exact (hi 13422 (by omega)).trans hc.destinationOffset_eq
  · exact (hi 13423 (by omega)).trans hc.destinationWords_eq
  · exact (hi 13424 (by omega)).trans hc.destinationStart_eq

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (L : Layout) (s : MachineState) (h : Inputs L s) :
    Cached L (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,destination,value,
      h.order_eq,h.rows_eq,h.cols_eq,h.count_eq,h.rowStart_eq,h.tile_eq,h.output_eq,h.temporary_eq,
      rowStride,temporaryCount,temporaryEnd,copiedRows,destinationStart] <;> omega

theorem copiedRows_bounds (L : Layout) : copiedRows L ≤ L.order ∧ copiedRows L ≤ L.rows-L.rowStart := by
  exact ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩

theorem writeback_width (L : Layout) (hCols : L.cols ≤ L.order) :
    rowStride L ≤ L.order*L.count := by
  exact Nat.mul_le_mul_right L.count hCols

theorem writeback_separate (L : Layout)
    (hBefore : L.output+2*(L.rows*rowStride L+L.cols*L.count+L.count) ≤ L.temporary) :
    L.temporary+copiedRows L*(2*(L.order*L.count)) ≤ destinationStart L ∨
      destinationStart L+copiedRows L*(2*rowStride L) ≤ L.temporary := by
  by_cases hz : copiedRows L=0
  · simpa only [hz,Nat.zero_mul,Nat.add_zero] using Nat.le_total L.temporary (destinationStart L)
  · have hBounds := copiedRows_bounds L
    have hRows : L.rowStart+copiedRows L ≤ L.rows := by omega
    have hm := Nat.mul_le_mul_right (rowStride L) hRows
    right
    dsimp only [destinationStart]
    nlinarith

end NLAPolynomialTileAccumulateData
