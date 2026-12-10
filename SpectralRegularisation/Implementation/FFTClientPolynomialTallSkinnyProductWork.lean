module

/- Attributed source port of PolynomialTallSkinnyProductWork; original pinned source SHA256 d9cf9205d264d078bf01c413723782947fd4f08afba1163e9302da9bd8e2636c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyReadyWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTilePhysicalFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyProduct
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyArguments NLAFFTClientPolynomialTallSkinnyReady
variable {q R : ℕ}

theorem product_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (outer inner : ℕ) (s : MachineState)
    (hpc : s.pc=address K scheme 16) (hc : Counted L s) (hp : Pointers L outer inner s)
    (hCols : L.cols ≤ L.order) (hKeep : L.keep ≤ 2*L.inputCount+1)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 18 ∧
      ticks ≤ NLAFFTClientPolynomialProductTileExecution.productTileClock K q R (productLayout L outer)+12 ∧
      Counted L t ∧ Pointers L outer inner t ∧
      NLAFFTClientPolynomialProductTileAlgebra.Updated (productLayout L outer) s.memory t.memory ∧
      (∀ z, (z < NLAFFTClientPolynomialProductTilePhysicalFrame.writeStart (productLayout L outer) ∨
        NLAFFTClientPolynomialProductTilePhysicalFrame.writeEnd (productLayout L outer) ≤ z) →
        (z < productArena L ∨ NLAFFTClientPolynomialProductTileExecution.endAddress K q R (productLayout L outer) ≤ z) →
          t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hLow : ∀ a∈productAssignments, destination a < 15000 := by
    simp [productAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hpReady,hsm,hsr,hidx,hHigh⟩:=arguments_execute K scheme L outer inner
    productAssignments 16 17 (by decide) rfl hLow s hpc hc hp
  have hReady:=product_ready L outer inner s hc.params hp
  have hi : NLAFFTClientPolynomialProductTileData.Inputs (productLayout L outer) {ready with pc:=0} := by
    constructor
    · simpa only [hidx] using hReady.order_eq
    · simpa only [hidx] using hReady.count_eq
    · simpa only [hidx] using hReady.rows_eq
    · simpa only [hidx] using hReady.cols_eq
    · simpa only [hidx] using hReady.keep_eq
    · simpa only [hidx] using hReady.rowStart_eq
    · simpa only [hidx] using hReady.left_eq
    · simpa only [hidx] using hReady.right_eq
    · simpa only [hidx] using hReady.output_eq
    · simpa only [hidx] using hReady.arena_eq
  have hPanels:=product_panels_before L
  have hOutputBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ productArena L := by
    apply hBefore.trans
    dsimp only [productArena,rightPanel,leftPanel]
    omega
  obtain ⟨tp,u,hep,hhp,hpu,htp,hUpdated,h0,h1,h2,h15,h16,hm,hidxp,hrp⟩:=
    NLAFFTClientPolynomialProductTilePhysicalFrame.productTileProgram_correct_physical K scheme hK hq
      (productLayout L outer) {ready with pc:=0} rfl hi hCols hKeep
      hPanels.1 hPanels.2 hOutputBefore
  have hCall:=execute_call K scheme 17 18
    (NLAFFTClientPolynomialProductTileProgram.productTileProgram K scheme) (by decide) rfl ready u hpr tp hep hhp
  have hExec : execute (tallSkinnyProgram K scheme) (11+(tp+1)) s=some (callResult K scheme 17 18 u) := by
    rw [execute_add,show execute (tallSkinnyProgram K scheme) 11 s=some ready by
      simpa [productAssignments] using hs,Option.bind_some]
    exact hCall
  refine ⟨11+(tp+1),callResult K scheme 17 18 u,hExec,rfl,by omega,?_,?_,?_,?_,?_,?_⟩
  · apply counted_transfer L ready _ hcr
    intro i hi
    exact hidxp i (by omega)
  · apply pointers_transfer L outer inner ready _ hpReady
    intro i hi
    exact hidxp i (by omega)
  · simpa only [callResult,relocateState,hsm] using hUpdated
  · simpa only [callResult,relocateState,hsm,productLayout] using hm
  · intro i hi
    exact (hidxp i (by omega)).trans (hHigh i (by omega))
  · intro i hi
    exact (hrp i hi).trans (congrFun hsr i)

end NLAFFTClientPolynomialTallSkinnyProduct
