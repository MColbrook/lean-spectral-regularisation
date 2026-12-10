module

public import SpectralRegularisation.Implementation.FastL1TreeParentMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed36-instruction descending parent loop. Each parent is visited
once, child indices are ordinary2*i+1/2*i+2, and no division or level table
is executed. The body uses the already checked sixteen-tick boundary copy. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentLoopProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114484 0,.literal 114485 1,.literal 114487 9,.literal 114494 2,
  .sub 114495 114481 114485,.add 114490 114495 114484]

def prepareAssignments : List Assignment := [
  .sub 114490 114490 114485,.mul 114492 114490 114494,
  .add 114492 114492 114485,.add 114493 114492 114485,
  .mul 114470 114492 114487,.add 114470 114483 114470,
  .mul 114471 114493 114487,.add 114471 114483 114471,
  .mul 114472 114490 114487,.add 114472 114483 114472]

def header : Program:=code setupAssignments 0++[.indexBranchLT 114484 114490 7 35]
def prepareCode : Program:=code prepareAssignments 7
def parentCode : Program:=NLAFastL1TreeParentMachine.parentProgram.map
  (relocateInstruction 17 (.copy 0 0 6))
def parentLoopProgram : Program:=header++prepareCode++parentCode++[.halt]

theorem header_length : header.length=7:=by simp [header,code_length,setupAssignments]
theorem prepareCode_length : prepareCode.length=10:=by simp [prepareCode,code_length,prepareAssignments]
theorem program_length : parentLoopProgram.length=36:=by
  simp [parentLoopProgram,header_length,prepareCode_length,parentCode,
    NLAFastL1TreeParentMachine.program_length]

theorem parent_embed : parentLoopProgram=embedProgram (header++prepareCode)
    NLAFastL1TreeParentMachine.parentProgram [.halt] (.copy 0 0 6) := by
  simp [parentLoopProgram,parentCode,embedProgram,header_length,prepareCode_length,List.append_assoc]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute parentLoopProgram 6 s=some (run setupAssignments s) := by
  have h:=code_execute setupAssignments []
    ([.indexBranchLT 114484 114490 7 35]++prepareCode++parentCode++[.halt]) s hp
  simpa only [parentLoopProgram,header,setupAssignments,List.length_cons,List.length_nil,
    List.nil_append,List.append_assoc] using h

theorem guard_true (s : MachineState) (hp : s.pc=6)
    (h : s.indices 114484<s.indices 114490) :
    execute parentLoopProgram 1 s=some {s with pc:=7} := by
  simp [execute,step,parentLoopProgram,header,code,setupAssignments,hp,h,instruction]

theorem guard_false (s : MachineState) (hp : s.pc=6)
    (h : ¬s.indices 114484<s.indices 114490) :
    execute parentLoopProgram 1 s=some {s with pc:=35} := by
  simp [execute,step,parentLoopProgram,header,code,setupAssignments,hp,h,instruction]

theorem prepare_execute (s : MachineState) (hp : s.pc=7) :
    execute parentLoopProgram 10 s=some (run prepareAssignments s) := by
  have h:=code_execute prepareAssignments header (parentCode++[.halt]) s
    (by simpa only [header_length] using hp)
  simpa only [parentLoopProgram,prepareCode,header_length,prepareAssignments,List.length_cons,
    List.length_nil,List.append_assoc] using h

theorem return_execute (s : MachineState)
    (hFetch : parentLoopProgram[s.pc]?=some (.copy 0 0 6)) :
    execute parentLoopProgram 1 s=some {s with pc:=6} := by
  simp [execute,step,hFetch]

theorem halted (s : MachineState) (hp : s.pc=35) : Halted parentLoopProgram s:=by
  simp [Halted,parentLoopProgram,header,code,setupAssignments,prepareCode,prepareAssignments,
    parentCode,NLAFastL1TreeParentMachine.parentProgram,hp,instruction,relocateInstruction]

end NLAFastL1TreeParentLoopProgram
end
