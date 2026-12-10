module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyBodyWork
public import SpectralRegularisation.Implementation.PolynomialTallSkinnyPanelWork
public import SpectralRegularisation.Implementation.PolynomialTallSkinnyProductWork
public import SpectralRegularisation.Implementation.PolynomialTallSkinnyStateWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyBodyFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTallSkinnyProgram NLAPolynomialTallSkinnyData
open NLAPolynomialTallSkinnyControl NLAPolynomialTallSkinnyPanel
open NLAPolynomialTallSkinnyProduct NLAPolynomialTallSkinnyState
open NLAPolynomialTallSkinnyBody
variable {q R : ℕ}


theorem body_execute_frames (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hpc : s.pc=address K scheme 12) (hc : Counted L s) (hp : Pointers L outer inner s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ (ticks : ℕ) (t left right : MachineState),
      execute (tallSkinnyProgram K scheme) ticks s=some t ∧ ticks ≤ bodyClock K q R L ∧
      (tallSkinnyProgram K scheme)[t.pc]?=some (.indexAdd 15102 15102 15011 (address K scheme 11)) ∧
      Counted L t ∧ t.indices 15102=inner ∧
      Pointers L outer (inner+1) (countedLoopBump t 15102 15011 (address K scheme 11)) ∧
      NLABatchedPolynomialWindowData.Completed (leftLayout L outer inner) left.memory s.memory (cells L) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L inner) right.memory left.memory (cells L) ∧
      (∀ z, z < L.arena → left.memory z=s.memory z) ∧
      (∀ z, z < L.arena → right.memory z=s.memory z) ∧
      (∀ z, z < rightPanel L → right.memory z=left.memory z) ∧
      NLAPolynomialProductTileAlgebra.Updated (productLayout L outer) right.memory t.memory ∧
      (∀ z, (z < NLAPolynomialProductTilePhysicalFrame.writeStart (productLayout L outer) ∨
        NLAPolynomialProductTilePhysicalFrame.writeEnd (productLayout L outer) ≤ z) →
        (z < L.arena ∨ NLAPolynomialProductTileExecution.endAddress K q R (productLayout L outer) ≤ z) →
          t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨tl,left,hEL,hPL,hTL,hCL,hpL,hLeftWords,hLM,hLI,hLR⟩:=
    panel_execute true K scheme L outer inner s hpc hc hp hLeft hRight
  obtain ⟨tr,right,hER,hPR,hTR,hCR,hpR,hRightWords,hRM,hRI,hRR⟩:=
    panel_execute false K scheme L outer inner left hPL hCL hpL hLeft hRight
  obtain ⟨tp,a,hEP,hPA,hTP,hCA,hpA,hProduct,hPM,hPI,hRP⟩:=
    product_execute K scheme hK hq L outer inner right hPR hCR hpR hCols hKeep hBefore
  have hKeeps : ∀ a∈innerAdvanceAssignments, ¬paramSlot (destination a) := by
    simp [innerAdvanceAssignments,destination,paramSlot]
  have hWrites : ∀ a∈innerAdvanceAssignments, destination a < 15200 := by
    simp [innerAdvanceAssignments,destination]
  obtain ⟨t,hEA,hPT,hCT,hAM,hAR,hAI,hAHigh⟩:=settings_execute K scheme L innerAdvanceAssignments
    18 19 (by decide) rfl hKeeps hWrites a hPA hCA.params
  have hEA2 : execute (tallSkinnyProgram K scheme) 2 a=some t := by
    simpa [innerAdvanceAssignments] using hEA
  have hExec : execute (tallSkinnyProgram K scheme) (tl+tr+tp+2) s=some t := by
    rw [execute_add,execute_add,execute_add,hEL,Option.bind_some,hER,Option.bind_some,hEP,Option.bind_some]
    exact hEA2
  let u:=run innerAdvanceAssignments {a with pc:=0}
  have hCInit : Counted L {a with pc:=0}:=counted_transfer L a _ hCA (fun _ _ => rfl)
  have hCU : Counted L u:=counted_run_high L innerAdvanceAssignments {a with pc:=0} hCInit
    (by simp [innerAdvanceAssignments,destination])
  have hCounted : Counted L t:=counted_transfer_low L u t hCU (fun i _ _ => congrFun hAI i)
  have hpInit : Pointers L outer inner {a with pc:=0}:=
    pointers_transfer L outer inner a _ hpA (fun _ _ => rfl)
  have hpU:=inner_advanced_pointers L outer inner {a with pc:=0} hCInit.params hpInit (address K scheme 11)
  have hBumpIndices : (countedLoopBump t 15102 15011 (address K scheme 11)).indices=
      (countedLoopBump u 15102 15011 (address K scheme 11)).indices := by
    simp only [countedLoopBump,hAI,u]
  have hpNext : Pointers L outer (inner+1) (countedLoopBump t 15102 15011 (address K scheme 11)):=
    pointers_transfer L outer (inner+1) _ _ hpU (fun i _ => congrFun hBumpIndices i)
  have hCounter : t.indices 15102=inner := by
    simp [hAI,innerAdvanceAssignments,run,applyAssignment,destination,value,hpA.inner_eq]
  have hBudget:=NLAPolynomialProductTileRuntime.productTileClock_bound K q R (productLayout L outer) hCols
  change NLAPolynomialProductTileExecution.productTileClock K q R (productLayout L outer) ≤
    NLAPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+
      400*(cells L*(L.keep+1)+L.order+1) at hBudget
  have hEndFloor : productArena L ≤
      NLAPolynomialProductTileExecution.endAddress K q R (productLayout L outer) := by
    apply (show productArena L ≤ NLAPolynomialProductTileData.temporaryEnd (productLayout L outer) from ?_).trans
      (le_max_right _ _)
    dsimp only [NLAPolynomialProductTileData.temporaryEnd,NLAPolynomialProductTileData.cropEnd,
      NLAPolynomialProductTileData.cropBase,NLAPolynomialProductTileData.coefficientBase,productLayout]
    omega
  have hPanelEnds : leftPanel L+2*panelCount L ≤ productArena L ∧
      rightPanel L+2*panelCount L ≤ productArena L := by
    dsimp only [productArena,rightPanel,leftPanel,panelWords]
    constructor <;> omega
  have hLeftMem : ∀ z, z < leftPanel L ∨ leftPanel L+2*panelCount L ≤ z → left.memory z=s.memory z := by
    simpa [panelLayout,leftLayout] using hLM
  have hRightMem : ∀ z, z < rightPanel L ∨ rightPanel L+2*panelCount L ≤ z → right.memory z=left.memory z := by
    simpa [panelLayout,rightLayout] using hRM
  refine ⟨tl+tr+tp+2,t,left,right,hExec,?_,?_,hCounted,hCounter,hpNext,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [bodyClock]
    nlinarith only [hTL,hTR,hTP,hBudget]
  · rw [hPT]
    exact inner_bump_instruction K scheme
  · simpa [panelLayout] using hLeftWords
  · simpa [panelLayout] using hRightWords
  · intro z hz
    exact hLeftMem z (Or.inl hz)
  · intro z hz
    exact (hRightMem z (Or.inl (by dsimp only [rightPanel,leftPanel];omega))).trans (hLeftMem z (Or.inl hz))
  · intro z hz
    exact hRightMem z (Or.inl hz)
  · simpa only [hAM] using hProduct
  · intro z hz hzt
    have hProd : z < productArena L ∨
        NLAPolynomialProductTileExecution.endAddress K q R (productLayout L outer) ≤ z := by
      rcases hzt with hzt|hzt
      · left;dsimp only [productArena,rightPanel,leftPanel];omega
      · exact Or.inr hzt
    have hFrameL : z < leftPanel L ∨ leftPanel L+2*panelCount L ≤ z := by
      rcases hzt with hzt|hzt
      · exact Or.inl hzt
      · right;omega
    have hFrameR : z < rightPanel L ∨ rightPanel L+2*panelCount L ≤ z := by
      rcases hzt with hzt|hzt
      · left;dsimp only [rightPanel,leftPanel];omega
      · right;omega
    exact (congrFun hAM z).trans ((hPM z hz hProd).trans ((hRightMem z hFrameR).trans (hLeftMem z hFrameL)))
  · intro i hi
    exact (hAHigh i hi).trans ((hPI i hi).trans ((hRI i hi).trans (hLI i hi)))
  · intro i hi
    exact (congrFun hAR i).trans ((hRP i hi).trans ((hRR i hi).trans (hLR i hi)))

end NLAPolynomialTallSkinnyBodyFrames
