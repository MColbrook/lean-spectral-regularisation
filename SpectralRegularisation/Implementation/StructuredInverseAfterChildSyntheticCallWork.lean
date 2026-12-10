module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildRepresentationWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildSyntheticCall
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildSetup NLAStructuredInverseAfterChildModel
  NLAStructuredInverseAfterChildRepresentation

theorem synthetic_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hOld : NLAStructuredInverseSchurProgram.Inputs (syntheticData d) s) (hLayout : Layout d)
    (hLow : ∀ x, x < d.base → s.memory x = original x)
    (hNeg : readRect s.memory (negativeBase d) d.n d.n = -readRect original d.k d.n d.n)
    (hAlg : AlgebraInputs d original)
    (hApart : ∀ i j : Fin d.n, leftValues d original i ≠ rightValues d original j)
    (hInjective : Function.Injective (leftValues d original)) :
    ∃ ticks final, ChainExecution [NLAStructuredInverseSchurProgram.schurProgram scheme] s ticks final ∧
      ticks ≤ NLAStructuredInverseSchurProgram.schurClock q R (syntheticData d)+1 ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.upperSolve (syntheticData d)) d.n d.n =
        readRect original d.t d.n d.n*readRect original d.q d.n d.n ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.lowerSolve (syntheticData d)) d.n d.n =
        readRect original d.p d.n d.n*readRect original d.t d.n d.n ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.correction (syntheticData d)) d.n d.n =
        (readRect original d.p d.n d.n*readRect original d.t d.n d.n)*readRect original d.q d.n d.n ∧
      Caches d final ∧ NLAStructuredInverseSchurProgram.Caches (syntheticData d) final ∧
      (∀ x, x < syntheticBase d ∨ NLAStructuredInverseSchurTrace.workspaceEnd q R (syntheticData d) ≤ x →
        final.memory x = s.memory x) ∧
      (∀ i, 4600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨hDisp,hTS,hST⟩ := synthetic_representation d original s.memory hLayout hLow hNeg hAlg
  have hNodes := nodes_frame d original s.memory hLayout hLow
  have hCross : ∀ i j : Fin d.n, NLAStructuredInverseSchurModel.leftValues (syntheticData d) s.memory i ≠
      NLAStructuredInverseSchurModel.rightValues (syntheticData d) s.memory j := by
    intro i j
    change rightValues d s.memory i ≠ leftValues d s.memory j
    rw [hNodes.1,hNodes.2]
    exact Ne.symm (hApart j i)
  have hRight : Function.Injective (NLAStructuredInverseSchurModel.rightValues (syntheticData d) s.memory) := by
    change Function.Injective (leftValues d s.memory)
    rw [hNodes.1]
    exact hInjective
  have hSource := NLAStructuredInverseSchurSetup.Inputs.transfer (syntheticData d) hOld
    (t := {s with pc := 0}) (by intro i hlo hhi;rfl)
  obtain ⟨t,final,he,hh,hpc,ht,hS,hTQ,hPT,hW,hFinal,hLive,hm,hi,hr⟩ :=
    NLAStructuredInverseSchurRoot.schurProgram_correct scheme hq (syntheticData d) {s with pc := 0}
      rfl hSource (synthetic_layout d hLayout) (readRect original d.schur d.n d.n) hTS hST hDisp hCross hRight
  have hT := raw_read_frame d original s.memory hLayout hLow d.t d.n d.n (by simp [rawSpans,squareWords])
  have hP := raw_read_frame d original s.memory hLayout hLow d.p d.n d.n (by simp [rawSpans,squareWords])
  have hQ := raw_read_frame d original s.memory hLayout hLow d.q d.n d.n (by simp [rawSpans,squareWords])
  change readRect final.memory (NLAStructuredInverseSchurProgram.upperSolve (syntheticData d)) d.n d.n =
    readRect s.memory d.t d.n d.n*readRect s.memory d.q d.n d.n at hTQ
  change readRect final.memory (NLAStructuredInverseSchurProgram.lowerSolve (syntheticData d)) d.n d.n =
    readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n at hPT
  change readRect final.memory (NLAStructuredInverseSchurProgram.correction (syntheticData d)) d.n d.n =
    (readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n)*readRect s.memory d.q d.n d.n at hW
  rw [hT,hQ] at hTQ
  rw [hP,hT] at hPT
  rw [hP,hT,hQ] at hW
  exact ⟨t+1+0,final,ChainExecution.cons _ [] s final final t 0 he hh (ChainExecution.nil final),
    by omega,hTQ,hPT,hW,Caches.transfer d h (by intro i hlo hhi;exact hi i (by omega)),hFinal,
    hm,by intro i hi';exact hi i (by omega),hr⟩

end NLAStructuredInverseAfterChildSyntheticCall
