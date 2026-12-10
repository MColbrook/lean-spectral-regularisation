module

public import SpectralRegularisation.Implementation.PolynomialTileAccumulateDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTileAccumulateReady
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTileAccumulateProgram NLAPolynomialTileAccumulateData

theorem gather_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    NLABatchedPolynomialWindowData.Inputs (windowLayout L) (run gatherAssignments {s with pc:=0}) := by
  constructor <;>
    simp [gatherAssignments,run,applyAssignment,destination,value,windowLayout,
      hc.order_eq,hc.rows_eq,hc.cols_eq,hc.count_eq,hc.rowStart_eq,
      hc.rowStride_eq,hc.rowCap_eq,hc.output_eq,hc.temporary_eq,hc.zero_eq]

theorem accumulate_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    let t:=run accumulateAssignments {s with pc:=0}
    t.indices 0=temporaryCount L ∧ t.indices 16=L.tile ∧ t.indices 17=L.temporary := by
  simp [accumulateAssignments,run,applyAssignment,destination,value,
    hc.countTotal_eq,hc.tile_eq,hc.temporary_eq,hc.zero_eq]

theorem writeback_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    let t:=run writebackAssignments {s with pc:=0}
    t.indices 0=copiedRows L ∧ t.indices 1=rowStride L ∧
      t.indices 2=L.order*L.count ∧ t.indices 3=rowStride L ∧
      t.indices 15=L.temporary ∧ t.indices 16=destinationStart L := by
  simp [writebackAssignments,run,applyAssignment,destination,value,
    hc.copiedRows_eq,hc.rowStride_eq,hc.sourceStride_eq,hc.temporary_eq,
    hc.destinationStart_eq,hc.zero_eq]

theorem return_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.count ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.rows_eq,hc.cols_eq,hc.count_eq,hc.output_eq,hc.temporaryEnd_eq,hc.zero_eq]

end NLAPolynomialTileAccumulateReady
