module

public import SpectralRegularisation.Implementation.FastL1TopTwoQueryRuntimeWork

@[expose] public section

/-! The exclusion query preserves the whole heap and all caller metadata
outside its private address scratch; REAL12 onward hold the accumulator. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoQueryFrames
open DeterministicSpectralRegularisation NLARealRegisterFrames
  NLAFastL1TopTwoQueryMachine NLAFastL1TopTwoQueryRuntime

theorem keeps_index (i : ℕ) (hi : i<114421 ∨ 114429 ≤ i) : programKeepsIndex queryProgram i := by
  simp [programKeepsIndex,queryProgram,Instruction.indexDestination]
  omega

theorem real_writes : programRealWritesBelow queryProgram 12 := by
  unfold programRealWritesBelow
  decide

theorem execution_frames (s final : MachineState) (ticks : ℕ)
    (he : execute queryProgram ticks s=some final) :
    (∀ i,i<114421 ∨ 114429 ≤ i → final.indices i=s.indices i) ∧
    (∀ i,12 ≤ i → final.registers i=s.registers i) := by
  exact ⟨fun i hi=>execute_keeps_index queryProgram i ticks s final (keeps_index i hi) he,
    execute_keeps_large_reals queryProgram 12 ticks s final real_writes he⟩

theorem output_memory (s : MachineState) : (queryOutput s).memory=s.memory := by
  unfold queryOutput
  split_ifs <;> rfl

theorem context_values (s : MachineState) :
    (flagState s).registers 0=s.memory (s.indices 114410+3) ∧
    (flagState s).registers 8=0 ∧
    (firstContext s).registers 1=s.memory (s.indices 114410+4) ∧
    (firstContext s).registers 2=s.memory (s.indices 114410+5) ∧
    (firstContext s).registers 7=s.registers 7 ∧
    (secondContext s).registers 3=s.memory (s.indices 114410+6) ∧
    (secondContext s).registers 8=0 ∧
    (secondContext s).indices 114424=s.indices 114410+6 := by
  simp [firstContext,secondContext,firstState,secondState,flagState,Nat.add_assoc]

end NLAFastL1TopTwoQueryFrames
end
