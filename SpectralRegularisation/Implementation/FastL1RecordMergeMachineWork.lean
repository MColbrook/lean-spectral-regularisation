module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork

@[expose] public section

/-! Fixed three-word record merge code, ported with attribution from the
checked scalar RealMergeMachine control graph. Every comparison and
three-word emission is ordinary code and will be charged afresh. Inputs
are private Nat114320..324; scratch is114330..342 and REAL0..5. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeMachine
open DeterministicSpectralRegularisation

def mergeProgram : Program := [
  .indexLiteral 114337 1 1,.indexLiteral 114338 0 2,.indexLiteral 114339 3 3,
  .indexAdd 114330 114322 114338 4,.indexAdd 114331 114323 114338 5,
  .indexAdd 114332 114324 114338 6,.indexMul 114333 114320 114339 7,
  .indexAdd 114333 114322 114333 8,.indexMul 114334 114321 114339 9,
  .indexAdd 114334 114323 114334 10,.indexAdd 114335 114320 114321 11,
  .indexLiteral 114336 0 12,.indexBranchLT 114336 114335 13 46,
  .indexBranchLT 114330 114333 14 32,.indexBranchLT 114331 114334 15 30,
  .read 0 114330 16,.read 3 114331 17,.branchLT 3 0 32 18,.branchLT 0 3 30 19,
  .indexAdd 114340 114330 114337 20,.indexAdd 114341 114331 114337 21,
  .read 1 114340 22,.read 4 114341 23,.branchLT 4 1 32 24,.branchLT 1 4 30 25,
  .indexAdd 114340 114340 114337 26,.indexAdd 114341 114341 114337 27,
  .read 2 114340 28,.read 5 114341 29,.branchLT 5 2 32 30,
  .indexAdd 114342 114330 114338 31,.indexAdd 114330 114330 114339 34,
  .indexAdd 114342 114331 114338 33,.indexAdd 114331 114331 114339 34,
  .read 0 114342 35,.write 114332 0 36,.indexAdd 114342 114342 114337 37,
  .indexAdd 114332 114332 114337 38,.read 0 114342 39,.write 114332 0 40,
  .indexAdd 114342 114342 114337 41,.indexAdd 114332 114332 114337 42,
  .read 0 114342 43,.write 114332 0 44,.indexAdd 114332 114332 114337 45,
  .indexAdd 114336 114336 114337 12,.halt]

def setupState (s : MachineState) : MachineState :=
  {s with
    pc:=12
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.indices
        114337 1) 114338 0) 114339 3) 114330 (s.indices 114322))
        114331 (s.indices 114323)) 114332 (s.indices 114324))
        114333 (3*s.indices 114320)) 114333 (s.indices 114322+3*s.indices 114320))
        114334 (3*s.indices 114321)) 114334 (s.indices 114323+3*s.indices 114321))
        114335 (s.indices 114320+s.indices 114321)) 114336 0}

def loadedKeys (s : MachineState) : MachineState :=
  {s with pc:=17,registers:=Function.update (Function.update s.registers
    0 (s.memory (s.indices 114330))) 3 (s.memory (s.indices 114331))}

def loadedLabels (s : MachineState) : MachineState :=
  {s with
    pc:=23
    indices:=Function.update (Function.update s.indices
      114340 (s.indices 114330+1)) 114341 (s.indices 114331+1)
    registers:=Function.update (Function.update s.registers
      1 (s.memory (s.indices 114330+1))) 4 (s.memory (s.indices 114331+1))}

def loadedPayloads (s : MachineState) : MachineState :=
  {s with
    pc:=29
    indices:=Function.update (Function.update s.indices
      114340 (s.indices 114340+1)) 114341 (s.indices 114341+1)
    registers:=Function.update (Function.update s.registers
      2 (s.memory (s.indices 114340+1))) 5 (s.memory (s.indices 114341+1))}

def pickedLeft (s : MachineState) : MachineState :=
  {s with pc:=34,indices:=Function.update (Function.update s.indices
    114342 (s.indices 114330)) 114330 (s.indices 114330+3)}

def pickedRight (s : MachineState) : MachineState :=
  {s with pc:=34,indices:=Function.update (Function.update s.indices
    114342 (s.indices 114331)) 114331 (s.indices 114331+3)}

def copyAdvance (s : MachineState) : MachineState :=
  {s with
    pc:=s.pc+4
    indices:=Function.update (Function.update s.indices
      114342 (s.indices 114342+1)) 114332 (s.indices 114332+1)
    registers:=Function.update s.registers 0 (s.memory (s.indices 114342))
    memory:=Function.update s.memory (s.indices 114332) (s.memory (s.indices 114342))}

def copyFinish (s : MachineState) : MachineState :=
  {s with
    pc:=12
    indices:=Function.update (Function.update s.indices
      114332 (s.indices 114332+1)) 114336 (s.indices 114336+1)
    registers:=Function.update s.registers 0 (s.memory (s.indices 114342))
    memory:=Function.update s.memory (s.indices 114332) (s.memory (s.indices 114342))}

def emitted (s : MachineState) : MachineState := copyFinish (copyAdvance (copyAdvance s))

theorem program_length : mergeProgram.length=47 := by decide

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute mergeProgram 12 s=some (setupState s) := by
  simp [execute,step,mergeProgram,hp,setupState,Nat.mul_comm]

theorem keys_execute (s : MachineState) (hp : s.pc=15) :
    execute mergeProgram 2 s=some (loadedKeys s) := by
  simp [execute,step,mergeProgram,hp,loadedKeys]

theorem labels_execute (s : MachineState) (hp : s.pc=19) (ho : s.indices 114337=1) :
    execute mergeProgram 4 s=some (loadedLabels s) := by
  simp [execute,step,mergeProgram,hp,ho,loadedLabels]

theorem payloads_execute (s : MachineState) (hp : s.pc=25) (ho : s.indices 114337=1) :
    execute mergeProgram 4 s=some (loadedPayloads s) := by
  simp [execute,step,mergeProgram,hp,ho,loadedPayloads]

theorem pick_left_execute (s : MachineState) (hp : s.pc=30)
    (hz : s.indices 114338=0) (ht : s.indices 114339=3) :
    execute mergeProgram 2 s=some (pickedLeft s) := by
  simp [execute,step,mergeProgram,hp,hz,ht,pickedLeft]

theorem pick_right_execute (s : MachineState) (hp : s.pc=32)
    (hz : s.indices 114338=0) (ht : s.indices 114339=3) :
    execute mergeProgram 2 s=some (pickedRight s) := by
  simp [execute,step,mergeProgram,hp,hz,ht,pickedRight]

theorem copy_advance_execute (s : MachineState) (hp : s.pc=34 ∨ s.pc=38)
    (ho : s.indices 114337=1) : execute mergeProgram 4 s=some (copyAdvance s) := by
  rcases hp with hp|hp <;> simp [execute,step,mergeProgram,hp,ho,copyAdvance]

theorem copy_finish_execute (s : MachineState) (hp : s.pc=42)
    (ho : s.indices 114337=1) : execute mergeProgram 4 s=some (copyFinish s) := by
  simp [execute,step,mergeProgram,hp,ho,copyFinish]

theorem emitted_execute (s : MachineState) (hp : s.pc=34) (ho : s.indices 114337=1) :
    execute mergeProgram 12 s=some (emitted s) := by
  have h1:=copy_advance_execute s (Or.inl hp) ho
  have ho1 : (copyAdvance s).indices 114337=1:=by simpa [copyAdvance] using ho
  have h2:=copy_advance_execute (copyAdvance s) (Or.inr (by simp [copyAdvance,hp])) ho1
  have ho2 : (copyAdvance (copyAdvance s)).indices 114337=1:=by
    simpa [copyAdvance] using ho
  have h3:=copy_finish_execute (copyAdvance (copyAdvance s)) (by simp [copyAdvance,hp]) ho2
  rw [show (12:ℕ)=4+(4+4) by decide,execute_add,h1,Option.bind_some,
    execute_add,h2,Option.bind_some]
  exact h3

theorem halted (s : MachineState) (hp : s.pc=46) : Halted mergeProgram s := by
  simp [Halted,mergeProgram,hp]

end NLAFastL1RecordMergeMachine
end
