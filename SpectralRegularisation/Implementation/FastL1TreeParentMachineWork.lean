module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! A fixed sixteen-tick parent update chooses the right valid child's
boundary, or the left child's boundary if the right child is empty. Every
source word is loaded before the three destination writes. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentMachine
open DeterministicSpectralRegularisation

def parentProgram : Program := [
  .indexLiteral 114478 1 1,.indexLiteral 114479 0 2,.read 0 114471 3,
  .literal 4 0 4,.branchLT 4 0 6 5,
  .indexAdd 114473 114470 114479 7,.indexAdd 114473 114471 114479 7,
  .read 1 114473 8,.indexAdd 114474 114473 114478 9,.read 2 114474 10,
  .indexAdd 114475 114474 114478 11,.read 3 114475 12,
  .write 114472 1 13,.indexAdd 114476 114472 114478 14,.write 114476 2 15,
  .indexAdd 114477 114476 114478 16,.write 114477 3 17,.halt]

def readyState (s : MachineState) : MachineState :=
  let f:=Function.update (Function.update s.indices 114478 1) 114479 0
  let r:=Function.update s.registers 0 (s.memory (s.indices 114471))
  {s with pc:=4,indices:=f,registers:=Function.update r 4 0}

def selected (s : MachineState) (source : ℕ) : MachineState :=
  {s with pc:=7,indices:=Function.update s.indices 114473 source}

def loaded (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114474 (s.indices 114473+1)
  let f:=Function.update f 114475 (s.indices 114473+2)
  let r:=Function.update s.registers 1 (s.memory (s.indices 114473))
  let r:=Function.update r 2 (s.memory (s.indices 114473+1))
  {s with pc:=12,indices:=f,registers:=Function.update r 3 (s.memory (s.indices 114473+2))}

def written (s : MachineState) : MachineState :=
  let m:=Function.update s.memory (s.indices 114472) (s.registers 1)
  let m:=Function.update m (s.indices 114472+1) (s.registers 2)
  let m:=Function.update m (s.indices 114472+2) (s.registers 3)
  let f:=Function.update s.indices 114476 (s.indices 114472+1)
  {s with pc:=17,memory:=m,indices:=Function.update f 114477 (s.indices 114472+2)}

theorem program_length : parentProgram.length=18 := by decide

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute parentProgram 4 s=some (readyState s) := by
  simp [execute,step,parentProgram,hp,readyState]

theorem select_left_execute (s : MachineState) (hp : s.pc=4)
    (hz : s.indices 114479=0) (h : ¬s.registers 4<s.registers 0) :
    execute parentProgram 2 s=some (selected s (s.indices 114470)) := by
  simp [execute,step,parentProgram,hp,hz,h,selected]

theorem select_right_execute (s : MachineState) (hp : s.pc=4)
    (hz : s.indices 114479=0) (h : s.registers 4<s.registers 0) :
    execute parentProgram 2 s=some (selected s (s.indices 114471)) := by
  simp [execute,step,parentProgram,hp,hz,h,selected]

theorem load_execute (s : MachineState) (hp : s.pc=7) (ho : s.indices 114478=1) :
    execute parentProgram 5 s=some (loaded s) := by
  simp [execute,step,parentProgram,hp,ho,loaded,Nat.add_assoc]

theorem write_execute (s : MachineState) (hp : s.pc=12) (ho : s.indices 114478=1) :
    execute parentProgram 5 s=some (written s) := by
  simp [execute,step,parentProgram,hp,ho,written,Nat.add_assoc]

theorem halted (s : MachineState) (hp : s.pc=17) : Halted parentProgram s := by
  simp [Halted,parentProgram,hp]

end NLAFastL1TreeParentMachine
end
