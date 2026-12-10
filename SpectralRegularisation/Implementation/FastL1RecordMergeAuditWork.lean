module

public import SpectralRegularisation.Implementation.FastL1RecordMergeMachineWork

@[expose] public section

/-! Syntactic write audit for the fixed record merge. Existing generic
instruction-frame proofs supply every execution frame. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeAudit
open DeterministicSpectralRegularisation NLARealRegisterFrames NLAFastL1RecordMergeMachine

theorem real_writes : programRealWritesBelow mergeProgram 6 := by
  unfold programRealWritesBelow
  decide

theorem keeps_index (i : ℕ) (hi : i<114330 ∨ 114343 ≤ i) : programKeepsIndex mergeProgram i := by
  simp [programKeepsIndex,mergeProgram,Instruction.indexDestination]
  omega

theorem execution_frames (s final : MachineState) (ticks : ℕ)
    (he : execute mergeProgram ticks s=some final) :
    (∀ i,i<114330 ∨ 114343 ≤ i → final.indices i=s.indices i) ∧
    (∀ i,6 ≤ i → final.registers i=s.registers i) := by
  exact ⟨fun i hi=>execute_keeps_index mergeProgram i ticks s final (keeps_index i hi) he,
    execute_keeps_large_reals mergeProgram 6 ticks s final real_writes he⟩

end NLAFastL1RecordMergeAudit
end
