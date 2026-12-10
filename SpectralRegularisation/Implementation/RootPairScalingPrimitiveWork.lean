module

public import SpectralRegularisation

@[expose] public section

/-! Ordinary absolute-value and max comparisons. Mathematical state functions
below describe actual ordinary instructions; they are not opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation

def absProgram (source destination : ℕ) : Program := [
  .literal 10 0 1, .branchLT source 10 2 3,
  .sub destination 10 source 4, .copy destination source 4, .halt]

def absState (source destination : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=4,registers:=(Function.update (Function.update s.registers 10 0)
    destination |s.registers source|)}

def maxProgram (left right destination : ℕ) : Program := [
  .branchLT left right 1 2, .copy destination right 3,
  .copy destination left 3, .halt]

def maxState (left right destination : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=3,registers:=(Function.update s.registers destination
    (max (s.registers left) (s.registers right)))}

theorem absProgram_execute (source destination : ℕ) (hs : source ≠ 10)
    (hd : destination ≠ 10) (s : MachineState) (hpc : s.pc=0) :
    execute (absProgram source destination) 3 s=some (absState source destination s) ∧
    Halted (absProgram source destination) (absState source destination s) := by
  classical
  by_cases h : s.registers source < 0
  · simp [execute,step,absProgram,absState,hpc,hs,hd,Ne.symm hs,Ne.symm hd,
      abs_of_neg h,h,Halted]
  · have hn : 0 ≤ s.registers source := le_of_not_gt h
    simp [execute,step,absProgram,absState,hpc,hs,hd,Ne.symm hs,Ne.symm hd,
      abs_of_nonneg hn,h,Halted]

theorem maxProgram_execute (left right destination : ℕ) (s : MachineState)
    (hpc : s.pc=0) :
    execute (maxProgram left right destination) 2 s=some (maxState left right destination s) ∧
    Halted (maxProgram left right destination) (maxState left right destination s) := by
  classical
  by_cases h : s.registers left < s.registers right
  · have hm := max_eq_right (le_of_lt h)
    simp [execute,step,maxProgram,maxState,hpc,h,hm,Halted]
  · have hm := max_eq_left (le_of_not_gt h)
    simp [execute,step,maxProgram,maxState,hpc,h,hm,Halted]

end NLARootPairScaling
end
