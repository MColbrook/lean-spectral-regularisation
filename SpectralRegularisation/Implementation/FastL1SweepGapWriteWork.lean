module

public import SpectralRegularisation.Implementation.FastL1SweepProgramWork

@[expose] public section

/-! Actual conditional update of the decoded original-label output word.
Even a skipped store is exactly the pointwise minimum update, so all
outside words and all tree/source spans are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepGapWrite
open DeterministicSpectralRegularisation NLAFastL1SweepProgram
attribute [local simp] header_length insertCode_length insertReturn_length queryLoad_length prefixCode_length
  decodeHeader_length decoderCode_length finishCode_length

def putMinimum (memory : ℕ → ℝ) (address : ℕ) (candidate : ℝ) : ℕ → ℝ:=
  Function.update memory address (min (memory address) candidate)

def output (s : MachineState) : MachineState :=
  {s with
    pc:=175
    registers:=Function.update s.registers 0 (s.memory (s.indices 114707))
    memory:=putMinimum s.memory (s.indices 114707) (s.registers 13)}

theorem update_execute (s : MachineState) (hp : s.pc=172) :
    ∃ ticks,execute sweepProgram ticks s=some (output s) ∧ ticks ≤ 3 := by
  by_cases h : s.registers 13<s.memory (s.indices 114707)
  · have hMin : min (s.memory (s.indices 114707)) (s.registers 13)=s.registers 13:=min_eq_right h.le
    exact ⟨3,by simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,finishCode,hp,h,output,putMinimum,hMin],by omega⟩
  · have hMin : min (s.memory (s.indices 114707)) (s.registers 13)=s.memory (s.indices 114707):=
      min_eq_left (le_of_not_gt h)
    exact ⟨2,by simp [execute,step,sweepProgram,List.getElem?_append,List.getElem_append,finishCode,hp,h,output,putMinimum,hMin],by omega⟩

theorem putMinimum_same (memory : ℕ → ℝ) (address : ℕ) (candidate : ℝ) :
    putMinimum memory address candidate address=min (memory address) candidate:=by simp [putMinimum]

theorem putMinimum_other (memory : ℕ → ℝ) (address : ℕ) (candidate : ℝ) (a : ℕ) (ha : a≠address) :
    putMinimum memory address candidate a=memory a:=by simp only [putMinimum,Function.update_of_ne ha]

theorem output_indices (s : MachineState) : (output s).indices=s.indices:=rfl

theorem output_registers (s : MachineState) (i : ℕ) (hi : i≠0) : (output s).registers i=s.registers i:=by
  simp only [output,Function.update_of_ne hi]

end NLAFastL1SweepGapWrite
end
