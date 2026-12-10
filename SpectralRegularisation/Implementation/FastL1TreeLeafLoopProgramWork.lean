module

public import SpectralRegularisation.Implementation.FastL1TreeLeafMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed24-instruction loop initializing valid leaves. The input n,P,
sorted-record base and tree base are ordinary Nat480..483. Padding is
already empty from the separately executed whole-arena zero kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafLoopProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114484 0,.literal 114485 1,.literal 114486 3,.literal 114487 9,
  .literal 114488 0,.add 114470 114482 114484,.sub 114489 114481 114485,
  .mul 114489 114489 114487,.add 114471 114483 114489]

def loopPrefix : Program:=code setupAssignments 0++[.indexBranchLT 114488 114480 10 23]

def leafCode : Program:=NLAFastL1TreeLeafMachine.leafProgram.map
  (relocateInstruction 10 (.indexAdd 114470 114470 114486 21))

def tail : Program:=[.indexAdd 114471 114471 114487 22,
  .indexAdd 114488 114488 114485 9,.halt]

def leafLoopProgram : Program:=loopPrefix++leafCode++tail

def bodyReturned (s : MachineState) : MachineState :=
  {s with pc:=22,indices:=Function.update (Function.update s.indices
    114470 (s.indices 114470+3)) 114471 (s.indices 114471+9)}

theorem prefix_length : loopPrefix.length=10:=by simp [loopPrefix,code_length,setupAssignments]
theorem program_length : leafLoopProgram.length=24:=by
  simp [leafLoopProgram,prefix_length,leafCode,NLAFastL1TreeLeafMachine.program_length,tail]

theorem leaf_embed : leafLoopProgram=embedProgram loopPrefix NLAFastL1TreeLeafMachine.leafProgram tail
    (.indexAdd 114470 114470 114486 21) := by
  simp [leafLoopProgram,leafCode,embedProgram,prefix_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute leafLoopProgram 9 s=some (run setupAssignments s) := by
  have h:=code_execute setupAssignments []
    ([.indexBranchLT 114488 114480 10 23]++leafCode++tail) s hp
  simpa only [leafLoopProgram,loopPrefix,setupAssignments,List.length_cons,List.length_nil,
    List.nil_append,List.append_assoc] using h

theorem guard_true (s : MachineState) (hp : s.pc=9)
    (h : s.indices 114488<s.indices 114480) :
    execute leafLoopProgram 1 s=some {s with pc:=10} := by
  simp [execute,step,leafLoopProgram,loopPrefix,code,setupAssignments,hp,h,instruction]

theorem guard_false (s : MachineState) (hp : s.pc=9)
    (h : ¬s.indices 114488<s.indices 114480) :
    execute leafLoopProgram 1 s=some {s with pc:=23} := by
  simp [execute,step,leafLoopProgram,loopPrefix,code,setupAssignments,hp,h,instruction]

theorem body_return_execute (s : MachineState)
    (hFetch : leafLoopProgram[s.pc]?=some (.indexAdd 114470 114470 114486 21))
    (hThree : s.indices 114486=3) (hNine : s.indices 114487=9) :
    execute leafLoopProgram 2 s=some (bodyReturned s) := by
  have h21 : leafLoopProgram[21]?=some (.indexAdd 114471 114471 114487 22):=rfl
  simp [execute,step,hFetch,h21,hThree,hNine,bodyReturned]

theorem bump_execute (s : MachineState) (hp : s.pc=22) (ho : s.indices 114485=1) :
    execute leafLoopProgram 1 s=some {s with pc:=9,indices:=Function.update s.indices 114488 (s.indices 114488+1)} := by
  simp [execute,step,leafLoopProgram,loopPrefix,code,setupAssignments,leafCode,
    NLAFastL1TreeLeafMachine.leafProgram,tail,hp,ho,instruction,relocateInstruction]

theorem halted (s : MachineState) (hp : s.pc=23) : Halted leafLoopProgram s:=by
  simp [Halted,leafLoopProgram,loopPrefix,code,setupAssignments,leafCode,
    NLAFastL1TreeLeafMachine.leafProgram,tail,hp,instruction,relocateInstruction]

end NLAFastL1TreeLeafLoopProgram
end
