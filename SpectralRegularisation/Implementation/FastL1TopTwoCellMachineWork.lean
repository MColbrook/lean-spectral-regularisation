module

public import SpectralRegularisation.Implementation.FastL1TopTwoMathWork

@[expose] public section

/-! Fixed ordinary code updating two distinct labelled minima. Cell
fields3..8 are first(flag,value,label),second(flag,value,label); fields0..2
are the static validity/boundary data. Point value/label enter in REAL6/7.
Every node update uses constant work and no natural-label decoding. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCellMachine
open DeterministicSpectralRegularisation

def updateProgram : Program := [
  .indexLiteral 114417 1 1,.indexLiteral 114418 3 2,
  .indexAdd 114411 114410 114418 3,.indexAdd 114412 114411 114417 4,
  .indexAdd 114413 114412 114417 5,.indexAdd 114414 114413 114417 6,
  .indexAdd 114415 114414 114417 7,.indexAdd 114416 114415 114417 8,
  .read 0 114411 9,.read 1 114412 10,.read 2 114413 11,
  .read 3 114414 12,.read 4 114415 13,.read 5 114416 14,
  .literal 8 0 15,.literal 9 1 16,.branchLT 8 0 21 17,
  .write 114411 9 18,.write 114412 6 19,.write 114413 7 20,.write 114414 8 34,
  .branchLT 6 1 22 27,.write 114415 1 23,.write 114416 2 24,
  .write 114414 9 25,.write 114412 6 26,.write 114413 7 34,
  .branchLT 7 2 29 28,.branchLT 2 7 29 34,.branchLT 8 3 30 31,
  .branchLT 6 4 31 34,.write 114414 9 32,.write 114415 6 33,
  .write 114416 7 34,.halt]

def pointerState (s : MachineState) : MachineState :=
  let b:=s.indices 114410
  let f:=Function.update s.indices 114417 1
  let f:=Function.update f 114418 3
  let f:=Function.update f 114411 (b+3)
  let f:=Function.update f 114412 (b+4)
  let f:=Function.update f 114413 (b+5)
  let f:=Function.update f 114414 (b+6)
  let f:=Function.update f 114415 (b+7)
  {s with pc:=8,indices:=Function.update f 114416 (b+8)}

def loadedState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 0 (s.memory (s.indices 114411))
  let r:=Function.update r 1 (s.memory (s.indices 114412))
  let r:=Function.update r 2 (s.memory (s.indices 114413))
  let r:=Function.update r 3 (s.memory (s.indices 114414))
  let r:=Function.update r 4 (s.memory (s.indices 114415))
  {s with pc:=14,registers:=Function.update r 5 (s.memory (s.indices 114416))}

def literalState (s : MachineState) : MachineState :=
  {s with pc:=16,registers:=Function.update (Function.update s.registers 8 0) 9 1}

def readyState (s : MachineState) : MachineState :=
  let b:=s.indices 114410
  let f:=Function.update s.indices 114417 1
  let f:=Function.update f 114418 3
  let f:=Function.update f 114411 (b+3)
  let f:=Function.update f 114412 (b+4)
  let f:=Function.update f 114413 (b+5)
  let f:=Function.update f 114414 (b+6)
  let f:=Function.update f 114415 (b+7)
  let f:=Function.update f 114416 (b+8)
  let r:=Function.update s.registers 0 (s.memory (b+3))
  let r:=Function.update r 1 (s.memory (b+4))
  let r:=Function.update r 2 (s.memory (b+5))
  let r:=Function.update r 3 (s.memory (b+6))
  let r:=Function.update r 4 (s.memory (b+7))
  let r:=Function.update r 5 (s.memory (b+8))
  let r:=Function.update r 8 0
  {s with pc:=16,indices:=f,registers:=Function.update r 9 1}

def emptyState (s : MachineState) : MachineState :=
  let m:=Function.update s.memory (s.indices 114411) (s.registers 9)
  let m:=Function.update m (s.indices 114412) (s.registers 6)
  let m:=Function.update m (s.indices 114413) (s.registers 7)
  {s with pc:=34,memory:=Function.update m (s.indices 114414) (s.registers 8)}

def promoteState (s : MachineState) : MachineState :=
  let m:=Function.update s.memory (s.indices 114415) (s.registers 1)
  let m:=Function.update m (s.indices 114416) (s.registers 2)
  let m:=Function.update m (s.indices 114414) (s.registers 9)
  let m:=Function.update m (s.indices 114412) (s.registers 6)
  {s with pc:=34,memory:=Function.update m (s.indices 114413) (s.registers 7)}

def secondState (s : MachineState) : MachineState :=
  let m:=Function.update s.memory (s.indices 114414) (s.registers 9)
  let m:=Function.update m (s.indices 114415) (s.registers 6)
  {s with pc:=34,memory:=Function.update m (s.indices 114416) (s.registers 7)}

theorem program_length : updateProgram.length=35 := by decide

theorem pointer_execute (s : MachineState) (hp : s.pc=0) :
    execute updateProgram 8 s=some (pointerState s) := by
  simp [execute,step,updateProgram,hp,pointerState,Nat.add_assoc]

theorem loaded_execute (s : MachineState) (hp : s.pc=8) :
    execute updateProgram 6 s=some (loadedState s) := by
  simp [execute,step,updateProgram,hp,loadedState]

theorem literal_execute (s : MachineState) (hp : s.pc=14) :
    execute updateProgram 2 s=some (literalState s) := by
  simp [execute,step,updateProgram,hp,literalState]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute updateProgram 16 s=some (readyState s) := by
  rw [show (16:ℕ)=8+(6+2) by decide,execute_add,pointer_execute s hp,Option.bind_some,
    execute_add,loaded_execute (pointerState s) rfl,Option.bind_some,
    literal_execute (loadedState (pointerState s)) rfl]
  rfl

theorem first_empty_execute (s : MachineState) (hp : s.pc=16)
    (h : ¬s.registers 8<s.registers 0) :
    execute updateProgram 5 s=some (emptyState s) := by
  simp [execute,step,updateProgram,hp,h,emptyState]

theorem first_present_execute (s : MachineState) (hp : s.pc=16)
    (h : s.registers 8<s.registers 0) :
    execute updateProgram 1 s=some {s with pc:=21} := by
  simp [execute,step,updateProgram,hp,h]

theorem promote_execute (s : MachineState) (hp : s.pc=21)
    (h : s.registers 6<s.registers 1) :
    execute updateProgram 6 s=some (promoteState s) := by
  simp [execute,step,updateProgram,hp,h,promoteState]

theorem first_retained_execute (s : MachineState) (hp : s.pc=21)
    (h : ¬s.registers 6<s.registers 1) :
    execute updateProgram 1 s=some {s with pc:=27} := by
  simp [execute,step,updateProgram,hp,h]

theorem same_label_execute (s : MachineState) (hp : s.pc=27)
    (h : s.registers 7=s.registers 2) :
    execute updateProgram 2 s=some {s with pc:=34} := by
  simp [execute,step,updateProgram,hp,h]

theorem different_label_execute (s : MachineState) (hp : s.pc=27)
    (h : s.registers 7≠s.registers 2) :
    ∃ ticks,execute updateProgram ticks s=some {s with pc:=29} ∧ ticks ≤ 2 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨1,by simp [execute,step,updateProgram,hp,h],by decide⟩
  · exact ⟨2,by simp [execute,step,updateProgram,hp,h,not_lt_of_ge h.le],by decide⟩

theorem second_empty_execute (s : MachineState) (hp : s.pc=29)
    (h : ¬s.registers 8<s.registers 3) :
    execute updateProgram 4 s=some (secondState s) := by
  simp [execute,step,updateProgram,hp,h,secondState]

theorem second_replace_execute (s : MachineState) (hp : s.pc=29)
    (hPresent : s.registers 8<s.registers 3) (h : s.registers 6<s.registers 4) :
    execute updateProgram 5 s=some (secondState s) := by
  simp [execute,step,updateProgram,hp,hPresent,h,secondState]

theorem second_retain_execute (s : MachineState) (hp : s.pc=29)
    (hPresent : s.registers 8<s.registers 3) (h : ¬s.registers 6<s.registers 4) :
    execute updateProgram 2 s=some {s with pc:=34} := by
  simp [execute,step,updateProgram,hp,hPresent,h]

theorem halted (s : MachineState) (hp : s.pc=34) : Halted updateProgram s:=by
  simp [Halted,updateProgram,hp]

end NLAFastL1TopTwoCellMachine
end
