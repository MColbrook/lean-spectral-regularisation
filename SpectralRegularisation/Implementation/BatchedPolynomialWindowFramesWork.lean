module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowProgramWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowFrames
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram

theorem index_writes : programIndexWritesBelow panelProgram 12800 := by
  unfold programIndexWritesBelow
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow panelProgram 32 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem execute_frames (ticks : ℕ) (s t : MachineState)
    (he : execute panelProgram ticks s=some t) :
    (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
    (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  exact ⟨execute_keeps_large_indices panelProgram 12800 ticks s t index_writes he,
    NLARealRegisterFrames.execute_keeps_large_reals panelProgram 32 ticks s t real_writes he⟩

end NLABatchedPolynomialWindowFrames
