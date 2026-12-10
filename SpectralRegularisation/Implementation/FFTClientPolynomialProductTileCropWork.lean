module

/- Attributed source port of PolynomialProductTileCropWork; original pinned source SHA256 2b22ef925aadb3ce086883b30e6e911e7273e34ac24594a1e1d26cc07367a331. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileCrop
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialProductTileProgram NLAFFTClientPolynomialProductTileData
open NLAFFTClientPolynomialProductTileControl NLAFFTClientPolynomialProductTileReady
variable {q R : ℕ}

theorem crop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 3) (hc : Cached L s) :
    ∃ ticks t, execute (productTileProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 5 ∧ ticks ≤ cells L*(20*L.keep+41)+58 ∧ Cached L t ∧
      NLABatchedPolynomialWindowData.Completed (cropLayout L) t.memory s.memory (cells L) ∧
      (∀ z, z < cropBase L ∨ cropEnd L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 14100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hWrites : ∀ a∈cropAssignments, destination a < 14000 := by
    simp [cropAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx,hHigh⟩:=assignments_execute K scheme L cropAssignments 3 4
    (by decide) rfl hWrites s hpc hc
  have hReady:=crop_ready L s hc
  have hi : NLABatchedPolynomialWindowData.Inputs (cropLayout L) {ready with pc:=0} := by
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
  obtain ⟨tc,u,hec,hhc,hpu,htc,hWords,h0,h1,h2,h15,h16,hm,hidxc,hrc⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct (cropLayout L) {ready with pc:=0}
      rfl hi (crop_before L) (by simp [cropLayout])
  have hCall:=execute_call K scheme 4 5 NLABatchedPolynomialWindowProgram.panelProgram
    (by decide) rfl ready u hpr tc hec hhc
  have hExec : execute (productTileProgram K scheme) (15+(tc+1)) s=some (callResult K scheme 4 5 u) := by
    rw [execute_add,show execute (productTileProgram K scheme) 15 s=some ready by
      simpa [cropAssignments] using hs,Option.bind_some]
    exact hCall
  refine ⟨15+(tc+1),callResult K scheme 4 5 u,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [cropLayout] at htc
    rw [show 8*L.keep+12*L.keep+41=20*L.keep+41 by omega] at htc
    simpa only [cells] using (show 15+(tc+1) ≤ L.order*L.order*(20*L.keep+41)+58 by omega)
  · apply cached_transfer L ready _ hcr
    intro i hi
    exact hidxc i (by omega)
  · simpa only [cropLayout,cells,hsm,callResult,relocateState] using hWords
  · intro z hz
    apply (hm z ?_).trans (congrFun hsm z)
    simpa [cropLayout,cropEnd,keepCount,cells,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hz
  · intro i hi
    exact (hidxc i (by omega)).trans (hHigh i (by omega))
  · intro i hi
    exact (hrc i hi).trans (congrFun hsr i)

end NLAFFTClientPolynomialProductTileCrop
