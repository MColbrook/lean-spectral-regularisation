module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyReady
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTallSkinnyProgram NLAPolynomialTallSkinnyData

theorem zero_ready (L : Layout) (s : MachineState) (hc : Params L s) :
    let t:=run zeroAssignments {s with pc:=0}
    t.indices 0=outputWords L ∧ t.indices 16=L.output := by
  simp [zeroAssignments,run,applyAssignment,destination,value,hc.outputWords_eq,hc.output_eq,hc.zero_eq]

theorem row_cover_ready (L : Layout) (s : MachineState) (hc : Params L s) :
    let t:=run rowCoverAssignments {s with pc:=0}
    t.indices 1600=L.rows ∧ t.indices 1601=L.order := by
  simp [rowCoverAssignments,run,applyAssignment,destination,value,hc.rows_eq,hc.order_eq,hc.zero_eq]

theorem inner_cover_ready (L : Layout) (s : MachineState) (hc : Params L s) :
    let t:=run innerCoverAssignments {s with pc:=0}
    t.indices 1600=L.inner ∧ t.indices 1601=L.order := by
  simp [innerCoverAssignments,run,applyAssignment,destination,value,hc.inner_eq,hc.order_eq,hc.zero_eq]

theorem left_ready (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L outer inner s) :
    NLABatchedPolynomialWindowData.Inputs (leftLayout L outer inner) (run leftAssignments {s with pc:=0}) := by
  constructor <;> simp [leftAssignments,run,applyAssignment,destination,value,leftLayout,
    hc.order_eq,hc.rows_eq,hc.inner_eq,hc.count_eq,hc.leftStride_eq,hc.leftCap_eq,
    hc.left_eq,hc.leftPanel_eq,hc.zero_eq,hp.rowStart_eq,hp.innerStart_eq]

theorem right_ready (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L outer inner s) :
    NLABatchedPolynomialWindowData.Inputs (rightLayout L inner) (run rightAssignments {s with pc:=0}) := by
  constructor <;> simp [rightAssignments,run,applyAssignment,destination,value,rightLayout,
    hc.order_eq,hc.inner_eq,hc.cols_eq,hc.count_eq,hc.rightStride_eq,hc.rightCap_eq,
    hc.right_eq,hc.rightPanel_eq,hc.zero_eq,hp.innerStart_eq]

theorem product_ready (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L outer inner s) :
    NLAPolynomialProductTileData.Inputs (productLayout L outer) (run productAssignments {s with pc:=0}) := by
  constructor <;> simp [productAssignments,run,applyAssignment,destination,value,productLayout,
    hc.order_eq,hc.rows_eq,hc.cols_eq,hc.count_eq,hc.keep_eq,hc.leftPanel_eq,hc.rightPanel_eq,
    hc.output_eq,hc.productArena_eq,hc.zero_eq,hp.rowStart_eq]

theorem return_ready (L : Layout) (s : MachineState) (hc : Params L s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.rows_eq,hc.cols_eq,hc.keep_eq,hc.output_eq,hc.outputEnd_eq,hc.zero_eq]

end NLAPolynomialTallSkinnyReady
