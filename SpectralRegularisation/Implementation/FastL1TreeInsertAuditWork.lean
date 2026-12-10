module

public import SpectralRegularisation.Implementation.FastL1TreeInsertProgramWork

@[expose] public section

/-! Actual write audit for the whole add-only descent. The point value,
label and y-key persist across every node, and Root's Nat115xxx is framed. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertAudit
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode NLAFastL1TreeInsertProgram

theorem keeps_index (i : ℕ) (hi : i<114410 ∨ (114419 ≤ i ∧ i<114502) ∨ 114514 ≤ i) :
    programKeepsIndex insertProgram i := by
  simp [programKeepsIndex,insertProgram,header,code,setupAssignments,updateCode,
    NLAFastL1TopTwoCellMachine.updateProgram,guideCode,Instruction.indexDestination,
    relocateInstruction,instruction]
  omega

theorem real_writes : programRealWritesBelow insertProgram 14 := by
  unfold programRealWritesBelow
  decide

theorem keeps_point (i : ℕ) (hi : i=6 ∨ i=7) : programKeepsReal insertProgram i := by
  rcases hi with rfl|rfl <;> unfold programKeepsReal <;> decide

theorem execution_frames (s final : MachineState) (ticks : ℕ)
    (he : execute insertProgram ticks s=some final) :
    (∀ i,i<114410 ∨ (114419 ≤ i ∧ i<114502) ∨ 114514 ≤ i → final.indices i=s.indices i) ∧
    (∀ i,14 ≤ i → final.registers i=s.registers i) ∧
    final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 := by
  exact ⟨fun i hi=>execute_keeps_index insertProgram i ticks s final (keeps_index i hi) he,
    execute_keeps_large_reals insertProgram 14 ticks s final real_writes he,
    execute_keeps_real insertProgram 6 ticks s final (keeps_point 6 (Or.inl rfl)) he,
    execute_keeps_real insertProgram 7 ticks s final (keeps_point 7 (Or.inr rfl)) he⟩

end NLAFastL1TreeInsertAudit
end
