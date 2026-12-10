module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateMachineWork

@[expose] public section

/-! Syntactic whole-program frames, including all Root registers and the
sign parameters. Generation uses no scratch word beyond its output. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateFrames
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode NLAFastL1RecordGenerateMachine

theorem keeps_index (xOrder : Bool) (i : ℕ) (hi : i<114803 ∨ 114812 ≤ i) :
    programKeepsIndex (generateProgram xOrder) i := by
  cases xOrder <;> simp [programKeepsIndex,generateProgram,code,setupAssignments,bodyCode,
    Instruction.indexDestination,instruction] <;> omega

theorem real_writes (xOrder : Bool) : programRealWritesBelow (generateProgram xOrder) 6 := by
  cases xOrder <;> unfold programRealWritesBelow <;> decide

theorem execution_frames (xOrder : Bool) (s final : MachineState) (ticks : ℕ)
    (he : execute (generateProgram xOrder) ticks s=some final) :
    (∀ i,i<114803 ∨ 114812 ≤ i → final.indices i=s.indices i) ∧
    (∀ i,6 ≤ i → final.registers i=s.registers i) :=
  ⟨fun i hi=>execute_keeps_index _ i ticks s final (keeps_index xOrder i hi) he,
    execute_keeps_large_reals _ 6 ticks s final (real_writes xOrder) he⟩

end NLAFastL1RecordGenerateFrames
end
