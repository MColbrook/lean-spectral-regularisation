module

/- Attributed source port of PolynomialProductTileProductWork; original pinned source SHA256 ab323d542a09c1b5735397d2f045a5a5cc31c1f143f820c7d499e1506919c931. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileProduct
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData
open NLAFFTClientPolynomialProductTileControl NLAFFTClientPolynomialProductTileReady
variable {q R : ℕ}

theorem product_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState)
    (hpc : s.pc=address K scheme 1) (hc : Cached L s)
    (hLeft : L.left+2*(L.order*L.order)*L.inputCount ≤ L.arena)
    (hRight : L.right+2*(L.order*L.order)*L.inputCount ≤ L.arena) :
    ∃ ticks t, execute (productTileProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 3 ∧
      ticks ≤ NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount+7 ∧
      Cached L t ∧
      NLAFFTClientPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase L)
        (cells L) (samples L)
        (NLAFFTClientPolynomialMatrixCoefficientAlgebra.flatPolynomial
          (NLAFFTClientPolynomialMatrixCoefficientAlgebra.productPolynomial
            (NLAFFTClientPolynomialCoefficientArrayView.matrixPolynomial s.memory L.left L.order L.inputCount)
            (NLAFFTClientPolynomialCoefficientArrayView.matrixPolynomial s.memory L.right L.order L.inputCount)
            L.order) L.order) ∧
      NLAFFTClientPolynomialMatrixCoefficientFrame.Frame L.arena
        (NLAFFTClientPolynomialMatrixCoefficientData.endAddress K q R L.arena L.order L.inputCount)
        t.memory s.memory ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈productAssignments, destination a < 14000 := by
    simp [productAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx,hHigh⟩:=assignments_execute K scheme L productAssignments 1 2
    (by decide) rfl hWrites s hpc hc
  have hReady : ready.indices 0=L.order ∧ ready.indices 1=L.inputCount ∧
      ready.indices 15=L.left ∧ ready.indices 16=L.right ∧ ready.indices 17=L.arena := by
    simpa only [hidx] using product_ready L s hc
  obtain ⟨tp,u,hep,hhp,htp,h0,h1,h16,hWords,hFrame,hidxp,hrp⟩:=
    NLAFFTClientPolynomialMatrixCoefficientRawExecution.rawCoefficientProgram_correct K scheme hK hq
      L.order L.inputCount L.left L.right L.arena hLeft hRight {ready with pc:=0}
      rfl hReady.1 hReady.2.1 hReady.2.2.1 hReady.2.2.2.1 hReady.2.2.2.2
  have hCall:=execute_call K scheme 2 3
    (NLAFFTClientPolynomialMatrixCoefficientProgram.coefficientProgram K scheme) (by decide)
    rfl ready u hpr tp hep hhp
  have hExec : execute (productTileProgram K scheme) (6+(tp+1)) s=some (callResult K scheme 2 3 u) := by
    rw [execute_add,show execute (productTileProgram K scheme) 6 s=some ready by
      simpa [productAssignments] using hs,Option.bind_some]
    exact hCall
  refine ⟨6+(tp+1),callResult K scheme 2 3 u,hExec,rfl,by omega,?_,?_,?_,?_,?_⟩
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hidxp i (by omega)
  · simpa only [callResult,relocateState,hsm,cells,samples,coefficientBase_agrees L,
      NLAFFTClientPolynomialMatrixCoefficientData.samples] using hWords
  · simpa only [callResult,relocateState,hsm] using hFrame
  · intro i hi
    exact (hidxp i (by omega)).trans (hHigh i (by omega))
  · intro i hi
    exact (hrp i hi).trans (congrFun hsr i)

end NLAFFTClientPolynomialProductTileProduct
