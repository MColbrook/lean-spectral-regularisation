module

public import SpectralRegularisation.Implementation.RootInitialParametersDataWork

@[expose] public section

/-! The original SourceData H equals the source Parameters H exactly.
The larger computational precision cap containing L+1 is not substituted. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialParameters
open DeterministicSpectralRegularisation NLARootLocalStagePotential

theorem source_original_H {n : ℕ} {delta : ℝ} {s : MachineState} {p : Parameters}
    (hWords : Words n delta s p) (D : NLAResolventTrueVectors.SourceData n 1 1)
    (hSource : NLARootInitialReferenceController.SourceWords n s D) :
    D.H=H p := by
  rcases hSource with ⟨hB,hX,hW,hNodes,hQ,hS,hF0,hF,hH,hGap⟩
  simpa only [NLARootOldPoleSeedFacts.paperH,H,hWords.1,hWords.2.2.1] using hH

end NLARootInitialParameters
end
