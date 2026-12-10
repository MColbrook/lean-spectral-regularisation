module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallDataWork

@[expose] public section

/-! Exact original branch consequences. An individual call requires the
accelerated bad>m branch and W>=n; the return test is still first. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation

theorem selection_individual_branch (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (s : MachineState)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p s) (hc : s.indices 120190=1) :
    1048576 ≤ n ∧ NLARootLocalStagePotential.paperM n 0<NLAIndividualReferenceSelector.badCount s ∧
      n ≤ NLAIndividualReferenceSelector.totalWeight s := by
  have hf:=h.flag
  rw [hc] at hf
  have hLarge : ¬n<1048576 := by
    intro hs
    rw [if_pos hs] at hf
    split_ifs at hf <;> omega
  rw [if_neg hLarge] at hf
  have hBad : ¬NLAIndividualReferenceSelector.badCount s ≤ s.indices 107700 := by
    intro hb
    rw [if_pos hb] at hf
    omega
  rw [if_neg hBad] at hf
  refine ⟨by omega,?_,?_⟩
  · rw [←h.m_value]
    omega
  · by_contra hW
    rw [if_neg hW] at hf
    omega

end NLARootFirstIndividualCall
end

