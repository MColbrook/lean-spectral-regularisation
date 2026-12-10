module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Ten actual instructions fill one valid leaf's static boundary from
an ordinary three-word sorted y-record. Both source words are loaded
before any destination write, accepting arbitrary source/destination alias. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafMachine
open DeterministicSpectralRegularisation

def leafProgram : Program := [
  .indexLiteral 114475 1 1,.read 1 114470 2,
  .indexAdd 114472 114470 114475 3,.read 2 114472 4,.literal 0 1 5,
  .write 114471 0 6,.indexAdd 114473 114471 114475 7,.write 114473 1 8,
  .indexAdd 114474 114473 114475 9,.write 114474 2 10,.halt]

def loaded (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114475 1
  let f:=Function.update f 114472 (s.indices 114470+1)
  let r:=Function.update s.registers 1 (s.memory (s.indices 114470))
  let r:=Function.update r 2 (s.memory (s.indices 114470+1))
  {s with pc:=5,indices:=f,registers:=Function.update r 0 1}

def written (s : MachineState) : MachineState :=
  let m:=Function.update s.memory (s.indices 114471) (s.registers 0)
  let m:=Function.update m (s.indices 114471+1) (s.registers 1)
  let m:=Function.update m (s.indices 114471+2) (s.registers 2)
  let f:=Function.update s.indices 114473 (s.indices 114471+1)
  {s with pc:=10,memory:=m,indices:=Function.update f 114474 (s.indices 114471+2)}

theorem program_length : leafProgram.length=11 := by decide

theorem load_execute (s : MachineState) (hp : s.pc=0) :
    execute leafProgram 5 s=some (loaded s) := by
  simp [execute,step,leafProgram,hp,loaded]

theorem write_execute (s : MachineState) (hp : s.pc=5) (ho : s.indices 114475=1) :
    execute leafProgram 5 s=some (written s) := by
  simp [execute,step,leafProgram,hp,ho,written,Nat.add_assoc]

theorem leaf_execute (s : MachineState) (hp : s.pc=0) :
    execute leafProgram 10 s=some (written (loaded s)) := by
  rw [show (10:ℕ)=5+5 by decide,execute_add,load_execute s hp,Option.bind_some]
  exact write_execute _ rfl (by simp [loaded])

theorem halted (s : MachineState) (hp : s.pc=10) : Halted leafProgram s := by
  simp [Halted,leafProgram,hp]

end NLAFastL1TreeLeafMachine
end
