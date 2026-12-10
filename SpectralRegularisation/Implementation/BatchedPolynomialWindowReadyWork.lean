module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowReady
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData

theorem zero_ready (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    let t := run zeroAssignments {s with pc:=0}
    t.indices 0=2*L.outCount ∧ t.indices 16=outputCursor L done := by
  simp [zeroAssignments,run,applyAssignment,destination,value,
    hc.params.outputWords,hc.params.zero,hc.pointers.outputCursor]

theorem availability_ready (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    let t := run availabilityAssignments {s with pc:=0}
    t.indices 12732=L.rowCap-(L.rowStart+row)*L.rowStride := by
  simp [availabilityAssignments,run,applyAssignment,destination,value,
    hc.params.rowCap,hc.params.rowStride,hc.pointers.absoluteRow]

theorem copy_ready (clipped : Bool) (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    let t := run (copyAssignments clipped) {s with pc:=0}
    t.indices 0=2*(if clipped then s.indices 12732 else L.sourceCount) ∧
      t.indices 15=sourceCursor L row col ∧
      t.indices 16=outputCursor L done+2*L.shift := by
  cases clipped <;>
    simp [copyAssignments,run,applyAssignment,destination,value,
      hc.params.sourceCount,hc.params.two,hc.params.zero,hc.params.shiftWords,
      hc.pointers.sourceCursor,hc.pointers.outputCursor,Nat.mul_comm]

theorem advance_ready (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    let t := run advanceAssignments {s with pc:=0}
    t.indices 12713=col+1 ∧ t.indices 12715=L.colStart+(col+1) ∧
      t.indices 12717=sourceCursor L row (col+1) ∧
      t.indices 12718=outputCursor L (done+1) := by
  simp [advanceAssignments,run,applyAssignment,destination,value,
    hc.params.one,hc.params.colStep,hc.params.outputWords,
    hc.pointers.colCounter,hc.pointers.absoluteCol,
    hc.pointers.sourceCursor,hc.pointers.outputCursor,
    sourceCursor,outputCursor,Nat.add_mul,Nat.add_assoc]

theorem wrap_ready (L : Layout) (done row col : ℕ) (s : MachineState)
    (hp : Params L s)
    (hRow : s.indices 12712=row) (hAbsoluteRow : s.indices 12714=L.rowStart+row)
    (hRowBase : s.indices 12716=rowBase L row) :
    let t := run wrapAssignments {s with pc:=0}
    t.indices 12713=0 ∧ t.indices 12715=L.colStart ∧
      t.indices 12712=row+1 ∧ t.indices 12714=L.rowStart+(row+1) ∧
      t.indices 12716=rowBase L (row+1) ∧ t.indices 12717=sourceCursor L (row+1) 0 := by
  simp [wrapAssignments,run,applyAssignment,destination,value,
    hp.zero,hp.one,hp.colStart,hp.rowStep,hRow,hAbsoluteRow,hRowBase,
    rowBase,sourceCursor,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem return_ready (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    let t := run returnAssignments {s with pc:=0}
    t.indices 0=L.outRows ∧ t.indices 1=L.outCols ∧ t.indices 2=L.outCount ∧
      t.indices 15=L.output ∧ t.indices 16=outputCursor L done := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.params.outRows,hc.params.outCols,hc.params.outCount,hc.params.output,
    hc.params.zero,hc.pointers.outputCursor]

end NLABatchedPolynomialWindowReady
