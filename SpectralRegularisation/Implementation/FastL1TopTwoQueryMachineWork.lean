module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellDataWork

@[expose] public section

/-! Fixed constant-work query of one top-two cell. The original query
label enters as its exact real cast in REAL7. REAL10 is an explicit result
flag; REAL11 holds the minimum value when present. No label is decoded. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoQueryMachine
open DeterministicSpectralRegularisation

def queryProgram : Program := [
  .indexLiteral 114427 1 1,.indexLiteral 114428 3 2,
  .indexAdd 114421 114410 114428 3,.read 0 114421 4,
  .literal 8 0 5,.branchLT 8 0 6 17,
  .indexAdd 114422 114421 114427 7,.indexAdd 114423 114422 114427 8,
  .read 1 114422 9,.read 2 114423 10,
  .branchLT 7 2 15 11,.branchLT 2 7 15 12,
  .indexAdd 114424 114423 114427 13,.read 3 114424 14,
  .branchLT 8 3 18 17,.copy 11 1 16,.literal 10 1 21,
  .literal 10 0 21,.indexAdd 114425 114424 114427 19,
  .read 11 114425 20,.literal 10 1 21,.halt]

def flagState (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114427 1
  let f:=Function.update f 114428 3
  let f:=Function.update f 114421 (s.indices 114410+3)
  let r:=Function.update s.registers 0 (s.memory (s.indices 114410+3))
  {s with pc:=5,indices:=f,registers:=Function.update r 8 0}

def firstState (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114422 (s.indices 114421+1)
  let f:=Function.update f 114423 (s.indices 114421+2)
  let r:=Function.update s.registers 1 (s.memory (s.indices 114421+1))
  {s with pc:=10,indices:=f,registers:=Function.update r 2 (s.memory (s.indices 114421+2))}

def secondState (s : MachineState) : MachineState :=
  {s with
    pc:=14
    indices:=Function.update s.indices 114424 (s.indices 114423+1)
    registers:=Function.update s.registers 3 (s.memory (s.indices 114423+1))}

def emptyValue (s : MachineState) : MachineState :=
  {s with pc:=21,registers:=Function.update s.registers 10 0}

def firstValue (s : MachineState) : MachineState :=
  {s with pc:=21,registers:=Function.update (Function.update s.registers
    11 (s.registers 1)) 10 1}

def secondValue (s : MachineState) : MachineState :=
  {s with
    pc:=21
    indices:=Function.update s.indices 114425 (s.indices 114424+1)
    registers:=Function.update (Function.update s.registers
      11 (s.memory (s.indices 114424+1))) 10 1}

theorem program_length : queryProgram.length=22 := by decide

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute queryProgram 5 s=some (flagState s) := by
  simp [execute,step,queryProgram,hp,flagState]

theorem flag_present_execute (s : MachineState) (hp : s.pc=5)
    (h : s.registers 8<s.registers 0) : execute queryProgram 1 s=some {s with pc:=6} := by
  simp [execute,step,queryProgram,hp,h]

theorem flag_empty_execute (s : MachineState) (hp : s.pc=5)
    (h : ¬s.registers 8<s.registers 0) : execute queryProgram 2 s=some (emptyValue s) := by
  simp [execute,step,queryProgram,hp,h,emptyValue]

theorem first_execute (s : MachineState) (hp : s.pc=6) (ho : s.indices 114427=1) :
    execute queryProgram 4 s=some (firstState s) := by
  simp [execute,step,queryProgram,hp,ho,firstState,Nat.add_assoc]

theorem same_label_execute (s : MachineState) (hp : s.pc=10)
    (h : s.registers 7=s.registers 2) :
    execute queryProgram 2 s=some {s with pc:=12} := by
  simp [execute,step,queryProgram,hp,h]

theorem different_label_execute (s : MachineState) (hp : s.pc=10)
    (h : s.registers 7≠s.registers 2) :
    ∃ ticks,execute queryProgram ticks s=some {s with pc:=15} ∧ ticks ≤ 2 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨1,by simp [execute,step,queryProgram,hp,h],by decide⟩
  · exact ⟨2,by simp [execute,step,queryProgram,hp,h,not_lt_of_ge h.le],by decide⟩

theorem first_value_execute (s : MachineState) (hp : s.pc=15) :
    execute queryProgram 2 s=some (firstValue s) := by
  simp [execute,step,queryProgram,hp,firstValue]

theorem second_execute (s : MachineState) (hp : s.pc=12) (ho : s.indices 114427=1) :
    execute queryProgram 2 s=some (secondState s) := by
  simp [execute,step,queryProgram,hp,ho,secondState]

theorem second_empty_execute (s : MachineState) (hp : s.pc=14)
    (h : ¬s.registers 8<s.registers 3) : execute queryProgram 2 s=some (emptyValue s) := by
  simp [execute,step,queryProgram,hp,h,emptyValue]

theorem second_value_execute (s : MachineState) (hp : s.pc=14)
    (h : s.registers 8<s.registers 3) (ho : s.indices 114427=1) :
    execute queryProgram 4 s=some (secondValue s) := by
  simp [execute,step,queryProgram,hp,h,ho,secondValue]

theorem halted (s : MachineState) (hp : s.pc=21) : Halted queryProgram s := by
  simp [Halted,queryProgram,hp]

end NLAFastL1TopTwoQueryMachine
end
