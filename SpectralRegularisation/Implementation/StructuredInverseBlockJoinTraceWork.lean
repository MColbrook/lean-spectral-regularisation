module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinCropWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseBlockJoinProgram NLAStructuredInverseBlockJoinSetup NLAStructuredInverseBlockJoinCopy
  NLAStructuredInverseBlockJoinPrepare NLAStructuredInverseBlockJoinCrop
  NLAPositiveInverseOperations NLAPositiveInverseLayout NLAMatrixMemoryRefinement NLAPositiveGramSchur

theorem join_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (d : Data) (hn : 1 ≤ d.n) (s : MachineState) (h : Inputs d s) (hLayout : Layout d) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ joinClock d.n ∧
      splitMatrix d.n d.n (readMatrix final.memory d.output (d.n+d.n)) = Matrix.fromBlocks
        (readMatrix s.memory d.k d.n+readMatrix s.memory d.correction d.n)
        (-readMatrix s.memory d.upper d.n) (-readMatrix s.memory d.lower d.n)
        (readMatrix s.memory d.childInverse d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < d.scratch ∨ workspaceEnd d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tp,prepared,heP,htP,hControl,hInput,hK,hT,hU,hL,hW,hmP,hiP,hrP⟩ := prepare_trace d s h hLayout
  obtain ⟨ta,assembled,heA,htA,hControls,hBlocks,hmA,hiA,hrA⟩ :=
    NLAPositiveInverseOutputAssembly.output_assembly_trace scheme d.n 0 d.scratch 0 0 hn prepared hControl
  have hInputA : Inputs d assembled := Inputs.transfer d hInput (by intro i hlo hhi;exact hiA i (by omega) (by omega))
  obtain ⟨tc,final,heC,htC,hCrop,hmC,hiC,hrC⟩ := crop_trace d assembled hControls hInputA hLayout.2.2.2.2.2
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append heP heA) heC
  refine ⟨tp+ta+tc,final,?_,?_,?_,?_,?_,?_⟩
  · simpa only [sources,List.append_assoc] using hAll
  · unfold joinClock
    nlinarith only [htP,htA,htC]
  · rw [hCrop,hBlocks,hK,hW,hU,hL,hT]
  · intro x ho hw
    have hApart : x < output d.scratch (d.n+d.n) ∨
        output d.scratch (d.n+d.n)+2*(d.n+d.n)*(d.n+d.n) ≤ x := by
      rcases hw with hw|hw
      · exact Or.inl (hw.trans_le (by simp [output,slot]))
      · right
        exact (slot_gap d.scratch (d.n+d.n) (d.n+d.n) 2 28 (le_refl _) (by decide)).trans hw
    exact (hmC x ho).trans ((hmA x hApart).trans (hmP x hw))
  · intro i hi
    exact (hiC i hi).trans ((hiA i (by omega) (by omega)).trans (hiP i hi))
  · intro i hi
    exact (hrC i hi).trans ((hrA i hi).trans (hrP i hi))

end NLAStructuredInverseBlockJoinTrace
