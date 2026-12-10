module

/- Attributed source port of PolynomialTallSkinnyDataWork; original pinned source SHA256 468cdf632027b752c14ca13899055e48d7bc8159ccd65d993a465652f212265e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram

structure Layout where
  order : ℕ
  rows : ℕ
  inner : ℕ
  cols : ℕ
  inputCount : ℕ
  keep : ℕ
  left : ℕ
  right : ℕ
  output : ℕ
  arena : ℕ

def cells (L : Layout) : ℕ := L.order*L.order
def panelCount (L : Layout) : ℕ := cells L*L.inputCount
def panelWords (L : Layout) : ℕ := 2*panelCount L
def leftPanel (L : Layout) : ℕ := L.arena
def rightPanel (L : Layout) : ℕ := leftPanel L+panelWords L
def productArena (L : Layout) : ℕ := rightPanel L+panelWords L
def outputStride (L : Layout) : ℕ := L.cols*L.keep
def outputCount (L : Layout) : ℕ := L.rows*outputStride L
def outputWords (L : Layout) : ℕ := 2*outputCount L
def outputEnd (L : Layout) : ℕ := L.output+outputWords L
def leftStride (L : Layout) : ℕ := L.inner*L.inputCount
def leftCap (L : Layout) : ℕ := L.rows*leftStride L
def rightStride (L : Layout) : ℕ := L.cols*L.inputCount
def rightCap (L : Layout) : ℕ := L.inner*rightStride L

def leftLayout (L : Layout) (outer inner : ℕ) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.order,sourceRows:=L.rows,sourceCols:=L.inner,sourceCount:=L.inputCount,
    outCount:=L.inputCount,rowStart:=outer*L.order,colStart:=inner*L.order,
    rowStride:=leftStride L,colStride:=L.inputCount,rowCap:=leftCap L,outCols:=L.order,
    shift:=0,source:=L.left,output:=leftPanel L}

def rightLayout (L : Layout) (inner : ℕ) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.order,sourceRows:=L.inner,sourceCols:=L.cols,sourceCount:=L.inputCount,
    outCount:=L.inputCount,rowStart:=inner*L.order,colStart:=0,
    rowStride:=rightStride L,colStride:=L.inputCount,rowCap:=rightCap L,outCols:=L.order,
    shift:=0,source:=L.right,output:=rightPanel L}

def productLayout (L : Layout) (outer : ℕ) : NLAFFTClientPolynomialProductTileData.Layout :=
  {order:=L.order,inputCount:=L.inputCount,rows:=L.rows,cols:=L.cols,keep:=L.keep,
    rowStart:=outer*L.order,left:=leftPanel L,right:=rightPanel L,output:=L.output,
    arena:=productArena L}

structure Inputs (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 0=L.order
  rows_eq : s.indices 1=L.rows
  inner_eq : s.indices 2=L.inner
  cols_eq : s.indices 3=L.cols
  count_eq : s.indices 4=L.inputCount
  keep_eq : s.indices 5=L.keep
  left_eq : s.indices 15=L.left
  right_eq : s.indices 16=L.right
  output_eq : s.indices 17=L.output
  arena_eq : s.indices 18=L.arena

structure Params (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 15000=L.order
  rows_eq : s.indices 15001=L.rows
  inner_eq : s.indices 15002=L.inner
  cols_eq : s.indices 15003=L.cols
  count_eq : s.indices 15004=L.inputCount
  keep_eq : s.indices 15005=L.keep
  left_eq : s.indices 15006=L.left
  right_eq : s.indices 15007=L.right
  output_eq : s.indices 15008=L.output
  arena_eq : s.indices 15009=L.arena
  zero_eq : s.indices 15010=0
  one_eq : s.indices 15011=1
  two_eq : s.indices 15012=2
  cells_eq : s.indices 15013=cells L
  panelCount_eq : s.indices 15014=panelCount L
  panelWords_eq : s.indices 15015=panelWords L
  leftPanel_eq : s.indices 15016=leftPanel L
  rightPanel_eq : s.indices 15017=rightPanel L
  productArena_eq : s.indices 15018=productArena L
  outputStride_eq : s.indices 15019=outputStride L
  outputCount_eq : s.indices 15020=outputCount L
  outputWords_eq : s.indices 15021=outputWords L
  leftStride_eq : s.indices 15022=leftStride L
  leftCap_eq : s.indices 15023=leftCap L
  rightStride_eq : s.indices 15024=rightStride L
  rightCap_eq : s.indices 15025=rightCap L
  outputEnd_eq : s.indices 15028=outputEnd L

structure Counted (L : Layout) (s : MachineState) : Prop where
  params : Params L s
  rows : s.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order
  inner : s.indices 15027=NLAThinProductBlocking.blockCount L.inner L.order

structure Pointers (L : Layout) (outer inner : ℕ) (s : MachineState) : Prop where
  outer_eq : s.indices 15100=outer
  rowStart_eq : s.indices 15101=outer*L.order
  inner_eq : s.indices 15102=inner
  innerStart_eq : s.indices 15103=inner*L.order

def paramSlot (i : ℕ) : Prop := (15000 ≤ i ∧ i ≤ 15025) ∨ i=15028

theorem params_transfer (L : Layout) (s t : MachineState) (hc : Params L s)
    (hi : ∀ i, paramSlot i → t.indices i=s.indices i) : Params L t := by
  constructor
  · exact (hi 15000 (by simp [paramSlot])).trans hc.order_eq
  · exact (hi 15001 (by simp [paramSlot])).trans hc.rows_eq
  · exact (hi 15002 (by simp [paramSlot])).trans hc.inner_eq
  · exact (hi 15003 (by simp [paramSlot])).trans hc.cols_eq
  · exact (hi 15004 (by simp [paramSlot])).trans hc.count_eq
  · exact (hi 15005 (by simp [paramSlot])).trans hc.keep_eq
  · exact (hi 15006 (by simp [paramSlot])).trans hc.left_eq
  · exact (hi 15007 (by simp [paramSlot])).trans hc.right_eq
  · exact (hi 15008 (by simp [paramSlot])).trans hc.output_eq
  · exact (hi 15009 (by simp [paramSlot])).trans hc.arena_eq
  · exact (hi 15010 (by simp [paramSlot])).trans hc.zero_eq
  · exact (hi 15011 (by simp [paramSlot])).trans hc.one_eq
  · exact (hi 15012 (by simp [paramSlot])).trans hc.two_eq
  · exact (hi 15013 (by simp [paramSlot])).trans hc.cells_eq
  · exact (hi 15014 (by simp [paramSlot])).trans hc.panelCount_eq
  · exact (hi 15015 (by simp [paramSlot])).trans hc.panelWords_eq
  · exact (hi 15016 (by simp [paramSlot])).trans hc.leftPanel_eq
  · exact (hi 15017 (by simp [paramSlot])).trans hc.rightPanel_eq
  · exact (hi 15018 (by simp [paramSlot])).trans hc.productArena_eq
  · exact (hi 15019 (by simp [paramSlot])).trans hc.outputStride_eq
  · exact (hi 15020 (by simp [paramSlot])).trans hc.outputCount_eq
  · exact (hi 15021 (by simp [paramSlot])).trans hc.outputWords_eq
  · exact (hi 15022 (by simp [paramSlot])).trans hc.leftStride_eq
  · exact (hi 15023 (by simp [paramSlot])).trans hc.leftCap_eq
  · exact (hi 15024 (by simp [paramSlot])).trans hc.rightStride_eq
  · exact (hi 15025 (by simp [paramSlot])).trans hc.rightCap_eq
  · exact (hi 15028 (by simp [paramSlot])).trans hc.outputEnd_eq

theorem counted_transfer (L : Layout) (s t : MachineState) (hc : Counted L s)
    (hi : ∀ i, 15000 ≤ i → t.indices i=s.indices i) : Counted L t := by
  refine ⟨params_transfer L s t hc.params ?_,(hi 15026 (by omega)).trans hc.rows,
    (hi 15027 (by omega)).trans hc.inner⟩
  intro i hslot
  exact hi i (by dsimp only [paramSlot] at hslot;omega)

theorem pointers_transfer (L : Layout) (outer inner : ℕ) (s t : MachineState)
    (hc : Pointers L outer inner s)
    (hi : ∀ i, 15100 ≤ i → t.indices i=s.indices i) : Pointers L outer inner t := by
  exact ⟨(hi 15100 (by omega)).trans hc.outer_eq,(hi 15101 (by omega)).trans hc.rowStart_eq,
    (hi 15102 (by omega)).trans hc.inner_eq,(hi 15103 (by omega)).trans hc.innerStart_eq⟩

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_params (L : Layout) (s : MachineState) (h : Inputs L s) :
    Params L (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,destination,value,
      h.order_eq,h.rows_eq,h.inner_eq,h.cols_eq,h.count_eq,h.keep_eq,
      h.left_eq,h.right_eq,h.output_eq,h.arena_eq,cells,panelCount,panelWords,
      leftPanel,rightPanel,productArena,outputStride,outputCount,outputWords,outputEnd,
      leftStride,leftCap,rightStride,rightCap]

theorem product_panels_before (L : Layout) :
    (productLayout L 0).left+2*(L.order*L.order)*L.inputCount ≤ productArena L ∧
      (productLayout L 0).right+2*(L.order*L.order)*L.inputCount ≤ productArena L := by
  dsimp only [productLayout,productArena,rightPanel,leftPanel,panelWords,panelCount,cells]
  constructor <;> nlinarith

end NLAFFTClientPolynomialTallSkinnyData
