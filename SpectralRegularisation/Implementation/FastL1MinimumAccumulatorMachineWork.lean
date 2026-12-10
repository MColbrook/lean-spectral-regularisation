module

public import SpectralRegularisation.Implementation.FastL1TopTwoMinimumBridgeWork

@[expose] public section

/-! Flagged scalar minimum accumulation. Empty inputs carry no finite
sentinel. All ties preserve the old minimum value. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1MinimumAccumulatorMachine
open DeterministicSpectralRegularisation NLARealRegisterFrames

def accumulateProgram : Program := [
  .literal 17 0 1,.branchLT 17 10 2 6,.branchLT 17 12 3 4,
  .branchLT 11 13 4 6,.copy 13 11 5,.copy 12 10 6,.halt]

def output (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 17 0
  if 0<s.registers 10 ∧ (¬0<s.registers 12 ∨ s.registers 11<s.registers 13) then
    {s with pc:=6,registers:=Function.update (Function.update r 13 (s.registers 11)) 12 (s.registers 10)}
  else {s with pc:=6,registers:=r}

theorem program_length : accumulateProgram.length=7:=by decide

theorem output_correct (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,execute accumulateProgram ticks s=some (output s) ∧ ticks ≤ 6 := by
  by_cases hNew : 0<s.registers 10
  · by_cases hOld : 0<s.registers 12
    · by_cases hLess : s.registers 11<s.registers 13
      · exact ⟨6,by simp [execute,step,accumulateProgram,hp,hNew,hOld,hLess,output],by omega⟩
      · exact ⟨4,by simp [execute,step,accumulateProgram,hp,hNew,hOld,hLess,output],by omega⟩
    · exact ⟨5,by simp [execute,step,accumulateProgram,hp,hNew,hOld,output],by omega⟩
  · exact ⟨2,by simp [execute,step,accumulateProgram,hp,hNew,output],by omega⟩

theorem output_halted (s : MachineState) : Halted accumulateProgram (output s) := by
  simp only [output]
  split_ifs <;> simp [Halted,accumulateProgram]

theorem output_memory (s : MachineState) : (output s).memory=s.memory := by
  simp only [output]
  split_ifs <;> rfl

theorem output_indices (s : MachineState) : (output s).indices=s.indices := by
  simp only [output]
  split_ifs <;> rfl

theorem keeps_index (i : ℕ) : programKeepsIndex accumulateProgram i := by
  simp [programKeepsIndex,accumulateProgram,Instruction.indexDestination]

theorem keeps_real (i : ℕ) (hi : i≠12 ∧ i≠13 ∧ i≠17) : programKeepsReal accumulateProgram i := by
  simp [programKeepsReal,accumulateProgram,registerDestination]
  omega

theorem real_writes : programRealWritesBelow accumulateProgram 18 := by
  unfold programRealWritesBelow
  decide

end NLAFastL1MinimumAccumulatorMachine
end
