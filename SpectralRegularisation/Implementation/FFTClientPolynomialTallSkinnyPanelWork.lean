module

/- Attributed source port of PolynomialTallSkinnyPanelWork; original pinned source SHA256 9bc972071151bab5c6649ca9620aa3e20c4024d9e13859ec623b1137675e39c9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyPanel
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyArguments NLAFFTClientPolynomialTallSkinnyReady
variable {q R : ℕ}

def panelLayout (left : Bool) (L : Layout) (outer inner : ℕ) : NLABatchedPolynomialWindowData.Layout :=
  if left then leftLayout L outer inner else rightLayout L inner

theorem panel_execute (left : Bool) (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hpc : s.pc=address K scheme (if left then 12 else 14))
    (hc : Counted L s) (hp : Pointers L outer inner s)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme (if left then 14 else 16) ∧
      ticks ≤ cells L*(20*L.inputCount+41)+58 ∧ Counted L t ∧ Pointers L outer inner t ∧
      NLABatchedPolynomialWindowData.Completed (panelLayout left L outer inner)
        t.memory s.memory (cells L) ∧
      (∀ z, z < (panelLayout left L outer inner).output ∨
        (panelLayout left L outer inner).output+2*panelCount L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let args:=if left then leftAssignments else rightAssignments
  let b:=if left then 12 else 14
  let cb:=if left then 13 else 15
  let next:=if left then 14 else 16
  have hBlock : block K scheme b=call K scheme b cb (program args) := by cases left <;> rfl
  have hLow : ∀ a∈args, destination a < 15000 := by
    cases left <;> simp [args,leftAssignments,rightAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hpReady,hsm,hsr,hidx,hHigh⟩:=arguments_execute K scheme L outer inner args b cb
    (by cases left <;> decide) hBlock hLow s hpc hc hp
  have hReady : NLABatchedPolynomialWindowData.Inputs (panelLayout left L outer inner)
      (run args {s with pc:=0}) := by
    cases left
    · simpa [args,panelLayout] using right_ready L outer inner s hc.params hp
    · simpa [args,panelLayout] using left_ready L outer inner s hc.params hp
  have hi : NLABatchedPolynomialWindowData.Inputs (panelLayout left L outer inner) {ready with pc:=0} := by
    constructor
    · simpa only [hidx] using hReady.outRows
    · simpa only [hidx] using hReady.sourceRows
    · simpa only [hidx] using hReady.sourceCols
    · simpa only [hidx] using hReady.sourceCount
    · simpa only [hidx] using hReady.outCount
    · simpa only [hidx] using hReady.rowStart
    · simpa only [hidx] using hReady.colStart
    · simpa only [hidx] using hReady.rowStride
    · simpa only [hidx] using hReady.colStride
    · simpa only [hidx] using hReady.rowCap
    · simpa only [hidx] using hReady.outCols
    · simpa only [hidx] using hReady.shift
    · simpa only [hidx] using hReady.source
    · simpa only [hidx] using hReady.output
  have hBefore : (panelLayout left L outer inner).source+
      2*((panelLayout left L outer inner).sourceRows*(panelLayout left L outer inner).rowStride+
        (panelLayout left L outer inner).sourceCols*(panelLayout left L outer inner).colStride+
        (panelLayout left L outer inner).sourceCount) ≤ (panelLayout left L outer inner).output := by
    cases left
    · change L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ rightPanel L
      apply hRight.trans
      dsimp only [rightPanel,leftPanel]
      omega
    · exact hLeft
  have hShift : (panelLayout left L outer inner).shift+(panelLayout left L outer inner).sourceCount ≤
      (panelLayout left L outer inner).outCount := by
    cases left <;> simp [panelLayout,leftLayout,rightLayout]
  obtain ⟨tw,u,hew,hhw,hpu,htw,hWords,h0,h1,h2,h15,h16,hm,hidxw,hrw⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct (panelLayout left L outer inner)
      {ready with pc:=0} rfl hi hBefore hShift
  have hKernelBlock : block K scheme cb=call K scheme cb next NLABatchedPolynomialWindowProgram.panelProgram := by
    cases left <;> rfl
  have hCall:=execute_call K scheme cb next NLABatchedPolynomialWindowProgram.panelProgram
    (by cases left <;> decide) hKernelBlock ready u hpr tw hew hhw
  have hLen : args.length=14 := by cases left <;> rfl
  have hExec : execute (tallSkinnyProgram K scheme) (15+(tw+1)) s=some (callResult K scheme cb next u) := by
    rw [execute_add,show execute (tallSkinnyProgram K scheme) 15 s=some ready by
      simpa only [hLen] using hs,Option.bind_some]
    exact hCall
  have hCount : tw ≤ cells L*(20*L.inputCount+41)+42 := by
    have hN : 8*L.inputCount+12*L.inputCount+41=20*L.inputCount+41 := by omega
    cases left <;> simpa [panelLayout,leftLayout,rightLayout,cells,hN] using htw
  refine ⟨15+(tw+1),callResult K scheme cb next u,hExec,rfl,by omega,?_,?_,?_,?_,?_,?_⟩
  · apply counted_transfer L ready _ hcr
    intro i hi
    exact hidxw i (by omega)
  · apply pointers_transfer L outer inner ready _ hpReady
    intro i hi
    exact hidxw i (by omega)
  · cases left <;> simpa [panelLayout,leftLayout,rightLayout,cells,hsm,callResult,relocateState] using hWords
  · intro z hz
    apply (hm z ?_).trans (congrFun hsm z)
    cases left <;> simpa [panelLayout,leftLayout,rightLayout,panelCount,cells,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz
  · intro i hi
    exact (hidxw i (by omega)).trans (hHigh i (by omega))
  · intro i hi
    exact (hrw i hi).trans (congrFun hsr i)

end NLAFFTClientPolynomialTallSkinnyPanel
