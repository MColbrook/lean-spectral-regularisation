module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildJoinCallWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildTrace
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot NLAPositiveGramSchur
  NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildSetup NLAStructuredInverseAfterChildModel
  NLAStructuredInverseAfterChildNegative NLAStructuredInverseAfterChildSyntheticCall NLAStructuredInverseAfterChildJoinCall

def workspaceEnd (q R : ℕ) (d : Data) : ℕ := max (syntheticBase d)
  (max (NLAStructuredInverseSchurTrace.workspaceEnd q R (syntheticData d))
    (NLAStructuredInverseBlockJoinProgram.workspaceEnd (joinData d)))

theorem after_child_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (hn : 1 ≤ d.n) (s : MachineState) (h : Inputs d s) (hLayout : Layout d)
    (hAlg : AlgebraInputs d s.memory)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (leftValues d s.memory)) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ afterChildClock q R d ∧
      splitMatrix d.n d.n (NLAMatrixMemoryRefinement.readMatrix final.memory d.output (d.n+d.n)) = fromBlocks
        (readRect s.memory d.k d.n d.n+(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n)*readRect s.memory d.q d.n d.n)
        (-(readRect s.memory d.p d.n d.n*readRect s.memory d.t d.n d.n))
        (-(readRect s.memory d.t d.n d.n*readRect s.memory d.q d.n d.n))
        (readRect s.memory d.t d.n d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < d.base ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tp,prepared,heP,htP,hCacheP,hOldP,hNeg,hmP,hiP,hrP⟩ := negative_prefix_trace d s h hLayout
  have hLowP (x : ℕ) (hx : x < d.base) : prepared.memory x = s.memory x := hmP x (Or.inl hx)
  obtain ⟨ts,computed,heS,htS,hTQ,hPT,hW,hCacheS,hOldS,hmS,hiS,hrS⟩ :=
    synthetic_trace scheme hq d s.memory prepared hCacheP hOldP hLayout hLowP hNeg hAlg hApart hInjective
  have hBase : d.base ≤ syntheticBase d := by
    dsimp only [syntheticBase,negativeBase]
    omega
  have hLowS (x : ℕ) (hx : x < d.base) : computed.memory x = s.memory x :=
    (hmS x (Or.inl (hx.trans_le hBase))).trans (hLowP x hx)
  obtain ⟨tj,final,heJ,htJ,hBlocks,hmJ,hiJ,hrJ⟩ :=
    join_trace scheme d hn s.memory computed hCacheS hOldS hLayout hLowS hPT hTQ hW
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heP heS) heJ
  refine ⟨tp+ts+tj,final,?_,?_,hBlocks,?_,?_,?_⟩
  · simpa only [sources,List.cons_append,List.nil_append,List.append_assoc] using hAll
  · unfold afterChildClock
    omega
  · intro x ho hw
    have hJ : x < NLAStructuredInverseSchurProgram.liveEnd (syntheticData d) ∨
        NLAStructuredInverseBlockJoinProgram.workspaceEnd (joinData d) ≤ x := by
      rcases hw with hw|hw
      · left
        have hFirst : syntheticBase d ≤ NLAStructuredInverseSchurProgram.liveEnd (syntheticData d) := by
          simp only [NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
            NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
            NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
            NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
            NLAStructuredInverseSchurProgram.leftFactor,syntheticData]
          omega
        exact hw.trans_le (hBase.trans hFirst)
      · exact Or.inr ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
    have hS : x < syntheticBase d ∨ NLAStructuredInverseSchurTrace.workspaceEnd q R (syntheticData d) ≤ x := by
      rcases hw with hw|hw
      · exact Or.inl (hw.trans_le hBase)
      · exact Or.inr ((le_max_left _ _).trans ((le_max_right _ _).trans hw))
    have hP : x < d.base ∨ syntheticBase d ≤ x := by
      rcases hw with hw|hw
      · exact Or.inl hw
      · exact Or.inr ((le_max_left _ _).trans hw)
    exact (hmJ x ho hJ).trans ((hmS x hS).trans (hmP x hP))
  · intro i hi
    exact (hiJ i (by omega)).trans ((hiS i (by omega)).trans (hiP i hi))
  · intro i hi
    exact (hrJ i hi).trans ((hrS i hi).trans (hrP i hi))

end NLAStructuredInverseAfterChildTrace
