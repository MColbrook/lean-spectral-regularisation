module

public import SpectralRegularisation.Implementation.FastL1TreeInsertProgramWork

@[expose] public section

/-! Literal static-boundary comparisons. Equal y-keys use the original
label, ties select the left subtree, and an empty left subtree is skipped. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertCompare
open DeterministicSpectralRegularisation NLAFastL1TreeInsertProgram

def leftState (s : MachineState) : MachineState:=
  {s with pc:=5,indices:=Function.update s.indices 114502 (s.indices 114503)}

def rightState (s : MachineState) : MachineState:=
  {s with pc:=5,indices:=Function.update s.indices 114502 (s.indices 114504)}

@[reducible]
def leftTest (s : MachineState) : Prop:=s.registers 14<s.registers 11 ∨
  s.registers 14=s.registers 11 ∧ s.registers 7 ≤ s.registers 12

theorem empty_left_execute (s : MachineState) (hp : s.pc=49)
    (hz : s.indices 114510=0) (h : ¬s.registers 13<s.registers 10) :
    execute insertProgram 2 s=some (rightState s) := by
  have h49 : insertProgram[49]?=some (.branchLT 13 10 50 58):=rfl
  have h58 : insertProgram[58]?=some (.indexAdd 114502 114504 114510 5):=rfl
  simp [execute,step,hp,h49,h58,h,hz,rightState]

theorem nonempty_left_execute (s : MachineState) (hp : s.pc=49)
    (h : s.registers 13<s.registers 10) :
    execute insertProgram 1 s=some {s with pc:=50} := by
  have h49 : insertProgram[49]?=some (.branchLT 13 10 50 58):=rfl
  simp [execute,step,hp,h49,h]

theorem key_left_execute (s : MachineState) (hp : s.pc=54)
    (hz : s.indices 114510=0) (h : s.registers 14<s.registers 11) :
    execute insertProgram 2 s=some (leftState s) := by
  have h54 : insertProgram[54]?=some (.branchLT 14 11 57 55):=rfl
  have h57 : insertProgram[57]?=some (.indexAdd 114502 114503 114510 5):=rfl
  simp [execute,step,hp,h54,h57,h,hz,leftState]

theorem key_right_execute (s : MachineState) (hp : s.pc=54)
    (hz : s.indices 114510=0) (h : s.registers 11<s.registers 14) :
    execute insertProgram 3 s=some (rightState s) := by
  have h54 : insertProgram[54]?=some (.branchLT 14 11 57 55):=rfl
  have h55 : insertProgram[55]?=some (.branchLT 11 14 58 56):=rfl
  have h58 : insertProgram[58]?=some (.indexAdd 114502 114504 114510 5):=rfl
  simp [execute,step,hp,h54,h55,h58,h,hz,not_lt_of_ge h.le,rightState]

theorem equal_keys_left_execute (s : MachineState) (hp : s.pc=54)
    (hz : s.indices 114510=0) (hKey : s.registers 14=s.registers 11)
    (hLabel : s.registers 7 ≤ s.registers 12) :
    execute insertProgram 4 s=some (leftState s) := by
  have h54 : insertProgram[54]?=some (.branchLT 14 11 57 55):=rfl
  have h55 : insertProgram[55]?=some (.branchLT 11 14 58 56):=rfl
  have h56 : insertProgram[56]?=some (.branchLT 12 7 58 57):=rfl
  have h57 : insertProgram[57]?=some (.indexAdd 114502 114503 114510 5):=rfl
  simp [execute,step,hp,h54,h55,h56,h57,hKey,hz,not_lt_of_ge hLabel,leftState]

theorem equal_keys_right_execute (s : MachineState) (hp : s.pc=54)
    (hz : s.indices 114510=0) (hKey : s.registers 14=s.registers 11)
    (hLabel : ¬s.registers 7 ≤ s.registers 12) :
    execute insertProgram 4 s=some (rightState s) := by
  have h54 : insertProgram[54]?=some (.branchLT 14 11 57 55):=rfl
  have h55 : insertProgram[55]?=some (.branchLT 11 14 58 56):=rfl
  have h56 : insertProgram[56]?=some (.branchLT 12 7 58 57):=rfl
  have h58 : insertProgram[58]?=some (.indexAdd 114502 114504 114510 5):=rfl
  simp [execute,step,hp,h54,h55,h56,h58,hKey,hz,lt_of_not_ge hLabel,rightState]

theorem comparison_execute (s : MachineState) (hp : s.pc=54) (hz : s.indices 114510=0) :
    ∃ ticks,execute insertProgram ticks s=some (if leftTest s then leftState s else rightState s) ∧ ticks ≤ 4 := by
  rcases lt_trichotomy (s.registers 14) (s.registers 11) with h|h|h
  · have hTest : leftTest s:=Or.inl h
    exact ⟨2,by simpa only [if_pos hTest] using key_left_execute s hp hz h,by decide⟩
  · by_cases hLabel : s.registers 7 ≤ s.registers 12
    · have hTest : leftTest s:=Or.inr ⟨h,hLabel⟩
      exact ⟨4,by simpa only [if_pos hTest] using equal_keys_left_execute s hp hz h hLabel,by decide⟩
    · have hTest : ¬leftTest s:=by simp [leftTest,h,hLabel]
      exact ⟨4,by simpa only [if_neg hTest] using equal_keys_right_execute s hp hz h hLabel,by decide⟩
  · have hTest : ¬leftTest s:=by
      intro ht
      rcases ht with hKey|⟨hKey,_⟩ <;> linarith
    exact ⟨3,by simpa only [if_neg hTest] using key_right_execute s hp hz h,by decide⟩

end NLAFastL1TreeInsertCompare
end
