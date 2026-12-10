module

public import SpectralRegularisation

@[expose] public section

/-! A fixed real-array merge kernel for a charged bottom-up median sort.
Counts are input indices0/1, input bases15/16, destination17. The output
counter is7 and the total count8. Ties select the left input. This file
proves actual finite instruction blocks, not the whole sorting algorithm.
It reuses the pinned machine semantics and Mathlib simplifier/finite decide
proofs; no native-execution result is used as proof evidence. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeMachine
open DeterministicSpectralRegularisation

def mergeProgram : Program := [
  .indexLiteral 9 1 1,.indexLiteral 10 0 2,
  .indexAdd 2 15 10 3,.indexAdd 3 16 10 4,.indexAdd 4 17 10 5,
  .indexAdd 5 15 0 6,.indexAdd 6 16 1 7,.indexAdd 8 0 1 8,
  .indexLiteral 7 0 9,
  .indexBranchLT 7 8 10 22,
  .indexBranchLT 2 5 11 18,.indexBranchLT 3 6 12 15,
  .read 0 2 13,.read 1 3 14,.branchLT 1 0 18 15,
  .read 0 2 16,.write 4 0 17,.indexAdd 2 2 9 21,
  .read 0 3 19,.write 4 0 20,.indexAdd 3 3 9 21,
  .indexAdd 4 4 9 23,.halt,.indexAdd 7 7 9 9]

def setupState (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 9 1
  let f:=Function.update f 10 0
  let f:=Function.update f 2 (s.indices 15)
  let f:=Function.update f 3 (s.indices 16)
  let f:=Function.update f 4 (s.indices 17)
  let f:=Function.update f 5 (s.indices 15+s.indices 0)
  let f:=Function.update f 6 (s.indices 16+s.indices 1)
  let f:=Function.update f 8 (s.indices 0+s.indices 1)
  {s with pc:=9,indices:=Function.update f 7 0}

def loadedBoth (s : MachineState) : MachineState :=
  let R:=Function.update s.registers 0 (s.memory (s.indices 2))
  {s with pc:=14,registers:=Function.update R 1 (s.memory (s.indices 3))}

def leftEmitted (s : MachineState) : MachineState :=
  {s with
    pc:=23
    registers:=Function.update s.registers 0 (s.memory (s.indices 2))
    indices:=Function.update (Function.update s.indices 2 (s.indices 2+1)) 4 (s.indices 4+1)
    memory:=Function.update s.memory (s.indices 4) (s.memory (s.indices 2))}

def rightEmitted (s : MachineState) : MachineState :=
  {s with
    pc:=23
    registers:=Function.update s.registers 0 (s.memory (s.indices 3))
    indices:=Function.update (Function.update s.indices 3 (s.indices 3+1)) 4 (s.indices 4+1)
    memory:=Function.update s.memory (s.indices 4) (s.memory (s.indices 3))}

theorem mergeProgram_length : mergeProgram.length=24 := by rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute mergeProgram 9 s=some (setupState s) := by
  simp [execute,step,mergeProgram,setupState,hpc]

theorem left_both_execute (s : MachineState) (hpc : s.pc=10)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 3 < s.indices 6)
    (hOne : s.indices 9=1) (hCompare : s.memory (s.indices 2) ≤ s.memory (s.indices 3)) :
    execute mergeProgram 9 s=some (leftEmitted (loadedBoth s)) := by
  simp [execute,step,mergeProgram,leftEmitted,loadedBoth,hpc,hLeft,hRight,hOne,
    not_lt.mpr hCompare]

theorem right_both_execute (s : MachineState) (hpc : s.pc=10)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 3 < s.indices 6)
    (hOne : s.indices 9=1) (hCompare : s.memory (s.indices 3) < s.memory (s.indices 2)) :
    execute mergeProgram 9 s=some (rightEmitted (loadedBoth s)) := by
  simp [execute,step,mergeProgram,rightEmitted,loadedBoth,hpc,hLeft,hRight,hOne,hCompare]

theorem left_only_execute (s : MachineState) (hpc : s.pc=10)
    (hLeft : s.indices 2 < s.indices 5) (hRight : s.indices 6 ≤ s.indices 3)
    (hOne : s.indices 9=1) :
    execute mergeProgram 6 s=some (leftEmitted s) := by
  simp [execute,step,mergeProgram,leftEmitted,hpc,hLeft,not_lt.mpr hRight,hOne]

theorem right_only_execute (s : MachineState) (hpc : s.pc=10)
    (hLeft : s.indices 5 ≤ s.indices 2) (hOne : s.indices 9=1) :
    execute mergeProgram 5 s=some (rightEmitted s) := by
  simp [execute,step,mergeProgram,rightEmitted,hpc,not_lt.mpr hLeft,hOne]

theorem header_execute (s : MachineState) (hpc : s.pc=9)
    (hMore : s.indices 7 < s.indices 8) :
    execute mergeProgram 1 s=some {s with pc:=10} := by
  simp [execute,step,mergeProgram,hpc,hMore]

theorem bump_execute (s : MachineState) (hpc : s.pc=23) (hOne : s.indices 9=1) :
    execute mergeProgram 1 s=some
      {s with pc:=9,indices:=Function.update s.indices 7 (s.indices 7+1)} := by
  simp [execute,step,mergeProgram,hpc,hOne]

theorem exhausted_execute (s : MachineState) (hpc : s.pc=9)
    (hDone : s.indices 8 ≤ s.indices 7) :
    execute mergeProgram 1 s=some {s with pc:=22} := by
  simp [execute,step,mergeProgram,hpc,not_lt.mpr hDone]

theorem merge_halted (s : MachineState) (hpc : s.pc=22) :
    Halted mergeProgram s := by simp [Halted,mergeProgram,hpc]

theorem mergeProgram_index_writes : programIndexWritesBelow mergeProgram 11 := by
  unfold programIndexWritesBelow
  decide

end NLARealMergeMachine
end
