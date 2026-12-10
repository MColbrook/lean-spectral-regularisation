module

/- Attributed source port of PolynomialTallSkinnyZeroWork; original pinned source SHA256 7b8d7356874701a3ea583ae2fde485b8a321f8d43272438b6481089d5ce9a5de. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyReadyWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyZero
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyControl NLAFFTClientPolynomialTallSkinnyReady
variable {q R : ℕ}

theorem zero_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 1) (hc : Params L s) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 3 ∧ ticks ≤ 8*outputCount L+9 ∧ Params L t ∧
      (∀ z < outputWords L, t.memory (L.output+z)=0) ∧
      (∀ z, z < L.output ∨ outputEnd L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hKeeps : ∀ a∈zeroAssignments, ¬paramSlot (destination a) := by
    simp [zeroAssignments,destination,paramSlot]
  have hWrites : ∀ a∈zeroAssignments, destination a < 15200 := by
    simp [zeroAssignments,destination]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx,hHigh⟩:=settings_execute K scheme L zeroAssignments 1 2
    (by decide) rfl hKeeps hWrites s hpc hc
  have hReady : ready.indices 0=outputWords L ∧ ready.indices 16=L.output := by
    simpa only [hidx] using zero_ready L s hc
  obtain ⟨tz,u,hez,hhz,hpu,hZero,hm,h0,hidxz,hrz,htz⟩:=
    NLAZeroWordArray.zeroProgram_correct (outputWords L) L.output {ready with pc:=0}
      rfl hReady.1 hReady.2
  have hCall:=execute_call K scheme 2 3 NLAZeroWordArray.zeroProgram
    (by decide) rfl ready u hpr tz hez hhz
  have hExec : execute (tallSkinnyProgram K scheme) (3+(tz+1)) s=some (callResult K scheme 2 3 u) := by
    rw [execute_add,show execute (tallSkinnyProgram K scheme) 3 s=some ready by
      simpa [zeroAssignments] using hs,Option.bind_some]
    exact hCall
  refine ⟨3+(tz+1),callResult K scheme 2 3 u,hExec,rfl,?_,?_,hZero,?_,?_,?_⟩
  · dsimp only [outputWords] at htz
    omega
  · apply params_transfer L ready _ hcr
    intro i hslot
    exact hidxz i (by dsimp only [paramSlot] at hslot;omega)
  · intro z hz
    exact (hm z (by simpa only [outputEnd] using hz)).trans (congrFun hsm z)
  · intro i hi
    exact (hidxz i (by omega)).trans (hHigh i hi)
  · intro i hi
    exact (hrz i (by omega)).trans (congrFun hsr i)

end NLAFFTClientPolynomialTallSkinnyZero
