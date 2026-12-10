module

public import SpectralRegularisation.Implementation.FastL1RecordMemoryWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed record generation from arbitrary paired source words. The
original label is an exact REAL counter; no decoding or oracle is used.
The Bool selects one of two fixed compile-time layouts (X-order/Y-order).
Each source pair is cached before any output word is written. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record

def setupAssignments : List Assignment := [
  .literal 114809 0,.literal 114806 1,.literal 114807 2,.literal 114808 3,.literal 114803 0,
  .add 114804 114801 114809,.add 114805 114802 114809]

def bodyCode (xOrder : Bool) : Program := [
  .indexBranchLT 114803 114800 10 27,.read 3 114804 11,.indexAdd 114810 114804 114806 12,
  .read 4 114810 13,.mul 3 20 3 14,.mul 4 21 4 15,.literal 0 0 16,
  .sub 0 0 (if xOrder then 3 else 4) 17,.copy 2 (if xOrder then 4 else 3) 18,
  .write 114805 0 19,.indexAdd 114811 114805 114806 20,.write 114811 1 21,
  .indexAdd 114811 114811 114806 22,.write 114811 2 23,.add 1 1 5 24,
  .indexAdd 114803 114803 114806 25,.indexAdd 114804 114804 114807 26,
  .indexAdd 114805 114805 114808 9,.halt]

def generateProgram (xOrder : Bool) : Program:=code setupAssignments 0++[
  .literal 1 0 8,.literal 5 1 9]++bodyCode xOrder

def setupState (s : MachineState) : MachineState :=
  let a:=run setupAssignments s
  {a with pc:=9,registers:=Function.update (Function.update a.registers 1 0) 5 1}

def readState (s : MachineState) : MachineState :=
  let x:=s.registers 20*s.memory (s.indices 114804)
  let y:=s.registers 21*s.memory (s.indices 114804+1)
  let r:=Function.update (Function.update s.registers 3 (s.memory (s.indices 114804)))
    4 (s.memory (s.indices 114804+1))
  {s with
    pc:=15
    registers:=Function.update (Function.update r 3 x) 4 y
    indices:=Function.update s.indices 114810 (s.indices 114804+1)}

def computeState (xOrder : Bool) (s : MachineState) : MachineState :=
  let k:=-(s.registers (if xOrder then 3 else 4))
  let p:=s.registers (if xOrder then 4 else 3)
  let r:=Function.update (Function.update s.registers 0 0) 0 k
  {s with pc:=18,registers:=Function.update r 2 p}

def storeState (s : MachineState) : MachineState :=
  let d:=s.indices 114805
  let m:=Function.update (Function.update (Function.update s.memory d (s.registers 0))
    (d+1) (s.registers 1)) (d+2) (s.registers 2)
  let i:=Function.update (Function.update s.indices 114811 (d+1)) 114811 (d+2)
  {s with pc:=23,memory:=m,indices:=i}

def advanceState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 114803 (s.indices 114803+1)
  let i:=Function.update i 114804 (s.indices 114804+2)
  let i:=Function.update i 114805 (s.indices 114805+3)
  {s with pc:=9,registers:=Function.update s.registers 1 (s.registers 1+1),indices:=i}

def rowState (xOrder : Bool) (s : MachineState) : MachineState:=
  advanceState (storeState (computeState xOrder (readState s)))

theorem program_length (xOrder : Bool) : (generateProgram xOrder).length=28:=by
  simp [generateProgram,code_length,setupAssignments,bodyCode]

theorem setup_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=0) :
    execute (generateProgram xOrder) 9 s=some (setupState s) := by
  have h:=code_execute setupAssignments [] ([.literal 1 0 8,.literal 5 1 9]++bodyCode xOrder) s hp
  have hSetup : execute (generateProgram xOrder) 7 s=some (run setupAssignments s):=by
    simpa only [generateProgram,setupAssignments,List.length_cons,List.length_nil,List.nil_append,List.append_assoc] using h
  have hpc : (run setupAssignments s).pc=7:=by simp [run_pc,setupAssignments,hp]
  have hFetch : (generateProgram xOrder)[(run setupAssignments s).pc]?=some (.literal 1 0 8):=by rw [hpc];rfl
  have hFirst : execute (generateProgram xOrder) 1 (run setupAssignments s)=
      some {(run setupAssignments s) with pc:=8,registers:=Function.update (run setupAssignments s).registers 1 0}:=by
    simp [execute,step,hFetch]
  rw [show 9=7+(1+1) by omega,execute_add,hSetup,Option.bind_some,execute_add,hFirst,Option.bind_some]
  simp [execute,step,generateProgram,code,setupAssignments,setupState,instruction]

theorem read_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=10) (hOne : s.indices 114806=1) :
    execute (generateProgram xOrder) 5 s=some (readState s) := by
  simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,hOne,readState]

theorem compute_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=15) :
    execute (generateProgram xOrder) 3 s=some (computeState xOrder s) := by
  cases xOrder <;> simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,computeState]

theorem store_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=18) (hOne : s.indices 114806=1) :
    execute (generateProgram xOrder) 5 s=some (storeState s) := by
  simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,hOne,storeState,Nat.add_assoc]

theorem advance_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=23)
    (hOne : s.indices 114806=1) (hTwo : s.indices 114807=2) (hThree : s.indices 114808=3)
    (hRealOne : s.registers 5=1) :
    execute (generateProgram xOrder) 4 s=some (advanceState s) := by
  simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,hOne,hTwo,hThree,
    hRealOne,advanceState]

theorem body_execute (xOrder : Bool) (s : MachineState) (hp : s.pc=10)
    (hOne : s.indices 114806=1) (hTwo : s.indices 114807=2) (hThree : s.indices 114808=3)
    (hRealOne : s.registers 5=1) : execute (generateProgram xOrder) 17 s=some (rowState xOrder s) := by
  rw [show 17=5+(3+(5+4)) by omega,execute_add,read_execute xOrder s hp hOne,Option.bind_some,
    execute_add,compute_execute xOrder _ rfl,Option.bind_some,execute_add,
    store_execute xOrder _ rfl (by simpa [computeState,readState] using hOne),Option.bind_some]
  exact advance_execute xOrder _ rfl
    (by simpa [storeState,computeState,readState] using hOne)
    (by simpa [storeState,computeState,readState] using hTwo)
    (by simpa [storeState,computeState,readState] using hThree)
    (by cases xOrder <;> simpa [storeState,computeState,readState] using hRealOne)

theorem guard_true (xOrder : Bool) (s : MachineState) (hp : s.pc=9)
    (h : s.indices 114803<s.indices 114800) :
    execute (generateProgram xOrder) 1 s=some {s with pc:=10} := by
  simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,h]

theorem guard_false (xOrder : Bool) (s : MachineState) (hp : s.pc=9)
    (h : ¬s.indices 114803<s.indices 114800) :
    execute (generateProgram xOrder) 1 s=some {s with pc:=27} := by
  simp [execute,step,generateProgram,code,setupAssignments,bodyCode,instruction,hp,h]

theorem halted (xOrder : Bool) (s : MachineState) (hp : s.pc=27) : Halted (generateProgram xOrder) s:=by
  simp [Halted,generateProgram,code,setupAssignments,bodyCode,instruction,hp]

end NLAFastL1RecordGenerateMachine
end
