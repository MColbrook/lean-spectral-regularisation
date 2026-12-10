module

/- Attributed source port of PolynomialTallSkinnyCorrectnessWork; original pinned source SHA256 1c18115034812e6fbfb0b3056a659e62b47c6f15c37bcdf409d48d66cae7d10c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyOuterContentLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyCorrectness
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyControl NLAFFTClientPolynomialTallSkinnyReady
open NLAFFTClientPolynomialTallSkinnyPrelude NLAFFTClientPolynomialTallSkinnyExecution
open NLAFFTClientPolynomialTallSkinnyInnerLoop
variable {q R : ℕ}

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ row < L.rows, ∀ col < L.cols, ∀ k < L.keep,
    NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep row col k=
      (NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial L initial row col).coeff k

theorem tallSkinnyProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState)
    (hpc : s.pc=0) (hi : Inputs L s) (hw : 0 < L.order)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hLeft : L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena)
    (hRight : L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output)
    (hRightInput : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      Halted (tallSkinnyProgram K scheme) t ∧ t.pc=address K scheme 23 ∧
      ticks ≤ gridClock K q R L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L ∧
      (∀ z, (z < L.output ∨ outputEnd L ≤ z) →
        (z < L.arena ∨ arenaEnd K q R L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨tp,ready,hEP,hPR,hTP,hCounted,hOuter,hStart,hZero,hMem,hIdx,hReal⟩:=
    prelude_execute K scheme L s hpc hi hw
  have hInv : NLAFFTClientPolynomialTallSkinnyOuterSemantic.Invariant K q R L s 0 ready := by
    refine ⟨⟨hCounted,hOuter,?_,?_,hIdx,hReal⟩,
      NLAFFTClientPolynomialTallSkinnyContent.outer_zero L s.memory ready.memory hZero⟩
    · simpa only [Nat.zero_mul] using hStart
    · intro z hz _
      exact hMem z hz
  obtain ⟨tl,u,hEL,hPU,hTL,hFinal⟩:=NLAFFTClientPolynomialTallSkinnyOuterContentLoop.outer_loop_execute K scheme hK hq L s ready hPR hInv
    hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  have hKeeps : ∀ a∈returnAssignments, ¬paramSlot (destination a) := by
    simp [returnAssignments,destination,paramSlot]
  have hWrites : ∀ a∈returnAssignments, destination a < 15200 := by
    simp [returnAssignments,destination]
  obtain ⟨t,hER,hPT,hCT,hRM,hRR,hRI,hRH⟩:=settings_execute K scheme L returnAssignments 22 23
    (by decide) rfl hKeeps hWrites u hPU hFinal.counted.params
  have hER6 : execute (tallSkinnyProgram K scheme) 6 u=some t := by
    simpa [returnAssignments] using hER
  have he : execute (tallSkinnyProgram K scheme) (tp+tl+6) s=some t := by
    rw [execute_add,execute_add,hEP,Option.bind_some,hEL,Option.bind_some]
    exact hER6
  have hReturn : t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L := by
    simpa only [hRI] using return_ready L u hFinal.counted.params
  have hProduct:=NLAFFTClientPolynomialTallSkinnyContent.outer_complete L s.memory u.memory
    (NLAThinProductBlocking.blockCount L.rows L.order) hFinal.content
    (NLAThinProductBlocking.blockCount_cover L.rows L.order hw)
  have hUpdated : Updated L s.memory t.memory := by
    intro row hr col hc k hk
    rw [hRM]
    exact hProduct row hr col hc k hk
  refine ⟨tp+tl+6,t,he,program_halted K scheme t hPT,hPT,?_,hUpdated,
    hReturn.1,hReturn.2.1,hReturn.2.2.1,hReturn.2.2.2.1,hReturn.2.2.2.2,?_,?_,?_⟩
  · dsimp only [gridClock]
    omega
  · intro z hz hzt
    exact (congrFun hRM z).trans (hFinal.memoryFrame z hz hzt)
  · intro i hi
    exact (hRH i hi).trans (hFinal.indexFrame i hi)
  · intro i hi
    exact (congrFun hRR i).trans (hFinal.realFrame i hi)


end NLAFFTClientPolynomialTallSkinnyCorrectness
