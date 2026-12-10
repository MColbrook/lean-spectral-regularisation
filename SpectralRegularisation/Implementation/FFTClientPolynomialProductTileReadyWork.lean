module

/- Attributed source port of PolynomialProductTileReadyWork; original pinned source SHA256 7590bcbbeae4b11d8146988dc68d27df14b364a3489da76103523b19c4b8612d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileReady
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData

theorem product_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    let t:=run productAssignments {s with pc:=0}
    t.indices 0=L.order ∧ t.indices 1=L.inputCount ∧ t.indices 15=L.left ∧
      t.indices 16=L.right ∧ t.indices 17=L.arena := by
  simp [productAssignments,run,applyAssignment,destination,value,
    hc.order_eq,hc.count_eq,hc.left_eq,hc.right_eq,hc.arena_eq,hc.zero_eq]

theorem crop_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    NLABatchedPolynomialWindowData.Inputs (cropLayout L) (run cropAssignments {s with pc:=0}) := by
  constructor <;>
    simp [cropAssignments,run,applyAssignment,destination,value,cropLayout,
      hc.order_eq,hc.keep_eq,hc.cropRowStride_eq,hc.samples_eq,hc.tableCount_eq,
      hc.coefficientBase_eq,hc.cropBase_eq,hc.zero_eq]

theorem accumulate_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    NLAPolynomialTileAccumulateData.Inputs (accumulateLayout L) (run accumulateAssignments {s with pc:=0}) := by
  constructor <;>
    simp [accumulateAssignments,run,applyAssignment,destination,value,accumulateLayout,
      hc.order_eq,hc.rows_eq,hc.cols_eq,hc.keep_eq,hc.rowStart_eq,hc.cropBase_eq,
      hc.output_eq,hc.cropEnd_eq,hc.zero_eq]

theorem return_ready (L : Layout) (s : MachineState) (hc : Cached L s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=temporaryEnd L := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.rows_eq,hc.cols_eq,hc.keep_eq,hc.output_eq,hc.temporaryEnd_eq,hc.zero_eq]

end NLAFFTClientPolynomialProductTileReady
