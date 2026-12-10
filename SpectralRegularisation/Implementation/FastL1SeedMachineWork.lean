module

public import SpectralRegularisation.Implementation.FastL1GapMathWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Linear-time attained-distance initialization: original point0 uses
point1, and every later original point uses point0. Absolute values are
ordinary guarded field operations; no finite infinity sentinel is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SeedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114824 0,.literal 114825 1,.literal 114826 2,.literal 114820 0,
  .add 114821 114001 114824,.add 114822 114300 114824]

def bodyCode : Program := [
  .indexBranchLT 114820 114379 8 30,.indexBranchLT 114820 114825 9 10,
  .indexAdd 114823 114001 114826 11,.indexAdd 114823 114001 114824 11,
  .read 0 114821 12,.indexAdd 114827 114821 114825 13,.read 1 114827 14,
  .read 2 114823 15,.indexAdd 114827 114823 114825 16,.read 3 114827 17,
  .sub 4 0 2 18,.sub 5 1 3 19,.branchLT 4 8 20 21,.sub 6 8 4 22,.copy 6 4 22,
  .branchLT 5 8 23 24,.sub 7 8 5 25,.copy 7 5 25,.add 0 6 7 26,.write 114822 0 27,
  .indexAdd 114820 114820 114825 28,.indexAdd 114821 114821 114826 29,
  .indexAdd 114822 114822 114825 7,.halt]

def seedProgram : Program:=code setupAssignments 0++[.literal 8 0 7]++bodyCode

def setupState (s : MachineState) : MachineState :=
  let a:=run setupAssignments s
  {a with pc:=7,registers:=Function.update a.registers 8 0}

def selectedState (s : MachineState) : MachineState :=
  {s with
    pc:=11
    indices:=Function.update s.indices 114823 (if s.indices 114820<1 then s.indices 114001+2 else s.indices 114001)}

def readState (s : MachineState) : MachineState :=
  let p:=s.indices 114821
  let q:=s.indices 114823
  let r:=Function.update (Function.update (Function.update (Function.update s.registers
    0 (s.memory p)) 1 (s.memory (p+1))) 2 (s.memory q)) 3 (s.memory (q+1))
  {s with
    pc:=19
    indices:=Function.update (Function.update s.indices 114827 (p+1)) 114827 (q+1)
    registers:=Function.update (Function.update r 4 (s.memory p-s.memory q)) 5 (s.memory (p+1)-s.memory (q+1))}

def absState (s : MachineState) : MachineState :=
  {s with pc:=25,registers:=Function.update (Function.update s.registers 6 |s.registers 4|) 7 |s.registers 5|}

def finishState (s : MachineState) : MachineState :=
  let value:=s.registers 6+s.registers 7
  let i:=Function.update s.indices 114820 (s.indices 114820+1)
  let i:=Function.update i 114821 (s.indices 114821+2)
  let i:=Function.update i 114822 (s.indices 114822+1)
  {s with
    pc:=7
    indices:=i
    registers:=Function.update s.registers 0 value
    memory:=Function.update s.memory (s.indices 114822) value}

def rowState (s : MachineState) : MachineState:=finishState (absState (readState (selectedState s)))

theorem program_length : seedProgram.length=31:=by simp [seedProgram,code_length,setupAssignments,bodyCode]

theorem setup_execute (s : MachineState) (hp : s.pc=0) : execute seedProgram 7 s=some (setupState s) := by
  have h:=code_execute setupAssignments [] ([.literal 8 0 7]++bodyCode) s hp
  have hSetup : execute seedProgram 6 s=some (run setupAssignments s):=by
    simpa only [seedProgram,setupAssignments,List.length_cons,List.length_nil,List.nil_append,List.append_assoc] using h
  have hpc : (run setupAssignments s).pc=6:=by simp [run_pc,setupAssignments,hp]
  have hFetch : seedProgram[(run setupAssignments s).pc]?=some (.literal 8 0 7):=by rw [hpc];rfl
  rw [show 7=6+1 by omega,execute_add,hSetup,Option.bind_some]
  simp [execute,step,hFetch,setupState]

theorem select_execute (s : MachineState) (hp : s.pc=8) (hZero : s.indices 114824=0)
    (hOne : s.indices 114825=1) (hTwo : s.indices 114826=2) :
    execute seedProgram 2 s=some (selectedState s) := by
  by_cases h : s.indices 114820<1 <;>
    simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hZero,hOne,hTwo,h,selectedState]

theorem read_execute (s : MachineState) (hp : s.pc=11) (hOne : s.indices 114825=1) :
    execute seedProgram 8 s=some (readState s) := by
  simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hOne,readState]

theorem abs_execute (s : MachineState) (hp : s.pc=19) (hZero : s.registers 8=0) :
    execute seedProgram 4 s=some (absState s) := by
  by_cases hX : s.registers 4<0
  · by_cases hY : s.registers 5<0
    · simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hZero,hX,hY,absState,
        abs_of_neg hX,abs_of_neg hY]
    · simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hZero,hX,hY,absState,
        abs_of_neg hX,abs_of_nonneg (le_of_not_gt hY)]
  · by_cases hY : s.registers 5<0
    · simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hZero,hX,hY,absState,
        abs_of_nonneg (le_of_not_gt hX),abs_of_neg hY]
    · simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hZero,hX,hY,absState,
        abs_of_nonneg (le_of_not_gt hX),abs_of_nonneg (le_of_not_gt hY)]

theorem finish_execute (s : MachineState) (hp : s.pc=25) (hOne : s.indices 114825=1) (hTwo : s.indices 114826=2) :
    execute seedProgram 5 s=some (finishState s) := by
  simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,hOne,hTwo,finishState]

theorem body_execute (s : MachineState) (hp : s.pc=8) (hZero : s.indices 114824=0)
    (hOne : s.indices 114825=1) (hTwo : s.indices 114826=2) (hRealZero : s.registers 8=0) :
    execute seedProgram 19 s=some (rowState s) := by
  rw [show 19=2+(8+(4+5)) by omega,execute_add,select_execute s hp hZero hOne hTwo,Option.bind_some,
    execute_add,read_execute _ rfl (by simpa [selectedState] using hOne),Option.bind_some,
    execute_add,abs_execute _ rfl (by simpa [readState,selectedState] using hRealZero),Option.bind_some]
  exact finish_execute _ rfl (by simpa [absState,readState,selectedState] using hOne)
    (by simpa [absState,readState,selectedState] using hTwo)

theorem guard_true (s : MachineState) (hp : s.pc=7) (h : s.indices 114820<s.indices 114379) :
    execute seedProgram 1 s=some {s with pc:=8} := by
  simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,h]

theorem guard_false (s : MachineState) (hp : s.pc=7) (h : ¬s.indices 114820<s.indices 114379) :
    execute seedProgram 1 s=some {s with pc:=30} := by
  simp [execute,step,seedProgram,code,setupAssignments,bodyCode,instruction,hp,h]

theorem halted (s : MachineState) (hp : s.pc=30) : Halted seedProgram s:=by
  simp [Halted,seedProgram,code,setupAssignments,bodyCode,instruction,hp]

end NLAFastL1SeedMachine
end
