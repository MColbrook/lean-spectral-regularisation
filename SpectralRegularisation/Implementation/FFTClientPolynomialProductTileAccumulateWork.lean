module

/- Attributed source port of PolynomialProductTileAccumulateWork; original pinned source SHA256 ec8e4b7d17d718021246dc0ff50fa9ffa279ba37b0e2f743b9a631f72639dd3c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileAccumulate
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData
open NLAFFTClientPolynomialProductTileControl NLAFFTClientPolynomialProductTileReady
variable {q R : ℕ}

theorem accumulate_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 5) (hc : Cached L s)
    (hCols : L.cols ≤ L.order)
    (hBefore : L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena) :
    ∃ ticks t, execute (productTileProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 7 ∧
      ticks ≤ NLAPolynomialTileAccumulateRuntime.tileClock (accumulateLayout L)+10 ∧ Cached L t ∧
      NLAPolynomialTileAccumulateState.Updated (accumulateLayout L) s.memory t.memory ∧
      (∀ z, (z < L.output ∨ L.output+2*(L.rows*(L.cols*L.keep)) ≤ z) →
        (z < cropEnd L ∨ temporaryEnd L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈accumulateAssignments, destination a < 14000 := by
    simp [accumulateAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx,hHigh⟩:=assignments_execute K scheme L accumulateAssignments 5 6
    (by decide) rfl hWrites s hpc hc
  have hReady:=accumulate_ready L s hc
  have hi : NLAPolynomialTileAccumulateData.Inputs (accumulateLayout L) {ready with pc:=0} := by
    constructor
    · simpa only [hidx] using hReady.order_eq
    · simpa only [hidx] using hReady.rows_eq
    · simpa only [hidx] using hReady.cols_eq
    · simpa only [hidx] using hReady.count_eq
    · simpa only [hidx] using hReady.rowStart_eq
    · simpa only [hidx] using hReady.tile_eq
    · simpa only [hidx] using hReady.output_eq
    · simpa only [hidx] using hReady.temporary_eq
  obtain ⟨ta,u,hea,hha,hpu,hta,hUpdated,h0,h1,h2,h15,h16,hm,hidxa,hra⟩:=
    NLAPolynomialTileAccumulateExecution.tileProgram_correct (accumulateLayout L)
      {ready with pc:=0} rfl hi hCols (tile_before L hBefore) (tile_separate L)
  have hCall:=execute_call K scheme 6 7 NLAPolynomialTileAccumulateProgram.tileProgram
    (by decide) rfl ready u hpr ta hea hha
  have hExec : execute (productTileProgram K scheme) (9+(ta+1)) s=some (callResult K scheme 6 7 u) := by
    rw [execute_add,show execute (productTileProgram K scheme) 9 s=some ready by
      simpa [accumulateAssignments] using hs,Option.bind_some]
    exact hCall
  refine ⟨9+(ta+1),callResult K scheme 6 7 u,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · change ta ≤ NLAPolynomialTileAccumulateRuntime.tileClock (accumulateLayout L) at hta
    omega
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hidxa i (by omega)
  · simpa only [callResult,relocateState,hsm] using hUpdated
  · simpa only [callResult,relocateState,hsm,accumulateLayout,
      NLAPolynomialTileAccumulateData.rowStride,NLAPolynomialTileAccumulateData.temporaryEnd,
      NLAPolynomialTileAccumulateData.temporaryCount,temporaryEnd,keepCount,cells] using hm
  · intro i hi
    exact (hidxa i (by omega)).trans (hHigh i (by omega))
  · intro i hi
    exact (hra i hi).trans (congrFun hsr i)

end NLAFFTClientPolynomialProductTileAccumulate
