module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed60-instruction add-only tree descent. The top-two cell is updated
on descent at every visited node. Child indices are2*i+1/2*i+2; all labels
remain exact REAL casts. There is no parent traversal, halving or decoder. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114510 0,.literal 114511 1,.literal 114512 2,.literal 114513 9,.literal 114502 0]

def header : Program:=code setupAssignments 0++[
  .indexMul 114410 114502 114513 6,.indexAdd 114410 114500 114410 7]

def updateCode : Program:=NLAFastL1TopTwoCellMachine.updateProgram.map
  (relocateInstruction 7 (.indexBranchLT 114502 114501 42 59))

def guideCode : Program:=[
  .indexMul 114503 114502 114512 43,.indexAdd 114503 114503 114511 44,
  .indexAdd 114504 114503 114511 45,.indexMul 114505 114503 114513 46,
  .indexAdd 114505 114500 114505 47,.read 10 114505 48,.literal 13 0 49,
  .branchLT 13 10 50 58,.indexAdd 114506 114505 114511 51,.read 11 114506 52,
  .indexAdd 114507 114506 114511 53,.read 12 114507 54,
  .branchLT 14 11 57 55,.branchLT 11 14 58 56,.branchLT 12 7 58 57,
  .indexAdd 114502 114503 114510 5,.indexAdd 114502 114504 114510 5,.halt]

def insertProgram : Program:=header++updateCode++guideCode

def nodeState (s : MachineState) : MachineState :=
  {s with pc:=7,indices:=Function.update (Function.update s.indices
    114410 (9*s.indices 114502)) 114410 (s.indices 114500+9*s.indices 114502)}

def guideReady (s : MachineState) : MachineState :=
  let left:=2*s.indices 114502+1
  let right:=left+1
  let address:=s.indices 114500+9*left
  let f:=Function.update s.indices 114503 (2*s.indices 114502)
  let f:=Function.update f 114503 left
  let f:=Function.update f 114504 right
  let f:=Function.update f 114505 (9*left)
  let f:=Function.update f 114505 address
  let r:=Function.update s.registers 10 (s.memory address)
  {s with pc:=49,indices:=f,registers:=Function.update r 13 0}

def boundaryReady (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114506 (s.indices 114505+1)
  let f:=Function.update f 114507 (s.indices 114505+2)
  let r:=Function.update s.registers 11 (s.memory (s.indices 114505+1))
  {s with pc:=54,indices:=f,registers:=Function.update r 12 (s.memory (s.indices 114505+2))}

theorem header_length : header.length=7:=by simp [header,code_length,setupAssignments]
theorem guideCode_length : guideCode.length=18:=by decide
theorem program_length : insertProgram.length=60:=by
  simp [insertProgram,header_length,updateCode,NLAFastL1TopTwoCellMachine.program_length,guideCode_length]

theorem update_embed : insertProgram=embedProgram header NLAFastL1TopTwoCellMachine.updateProgram
    guideCode (.indexBranchLT 114502 114501 42 59) := by
  simp [insertProgram,updateCode,embedProgram,header_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute insertProgram 5 s=some (run setupAssignments s) := by
  have h:=code_execute setupAssignments []
    ([.indexMul 114410 114502 114513 6,.indexAdd 114410 114500 114410 7]++updateCode++guideCode) s hp
  simpa only [insertProgram,header,setupAssignments,List.length_cons,List.length_nil,
    List.nil_append,List.append_assoc] using h

theorem node_execute (s : MachineState) (hp : s.pc=5) (hNine : s.indices 114513=9) :
    execute insertProgram 2 s=some (nodeState s) := by
  simp [execute,step,insertProgram,header,code,setupAssignments,hp,hNine,nodeState,instruction,Nat.mul_comm]

theorem guard_true (s : MachineState)
    (hFetch : insertProgram[s.pc]?=some (.indexBranchLT 114502 114501 42 59))
    (h : s.indices 114502<s.indices 114501) :
    execute insertProgram 1 s=some {s with pc:=42} := by simp [execute,step,hFetch,h]

theorem guard_false (s : MachineState)
    (hFetch : insertProgram[s.pc]?=some (.indexBranchLT 114502 114501 42 59))
    (h : ¬s.indices 114502<s.indices 114501) :
    execute insertProgram 1 s=some {s with pc:=59} := by simp [execute,step,hFetch,h]

theorem guide_setup_execute (s : MachineState) (hp : s.pc=42)
    (hOne : s.indices 114511=1) (hTwo : s.indices 114512=2) (hNine : s.indices 114513=9) :
    execute insertProgram 7 s=some (guideReady s) := by
  simp [execute,step,insertProgram,header,code,setupAssignments,updateCode,
    NLAFastL1TopTwoCellMachine.updateProgram,guideCode,hp,hOne,hTwo,hNine,guideReady,
    instruction,relocateInstruction,Nat.mul_comm]

theorem boundary_execute (s : MachineState) (hp : s.pc=50) (hOne : s.indices 114511=1) :
    execute insertProgram 4 s=some (boundaryReady s) := by
  simp [execute,step,insertProgram,header,code,setupAssignments,updateCode,
    NLAFastL1TopTwoCellMachine.updateProgram,guideCode,hp,hOne,boundaryReady,
    instruction,relocateInstruction,Nat.add_assoc]

theorem halted (s : MachineState) (hp : s.pc=59) : Halted insertProgram s:=by
  simp [Halted,insertProgram,header,code,setupAssignments,updateCode,
    NLAFastL1TopTwoCellMachine.updateProgram,guideCode,hp,instruction,relocateInstruction]

end NLAFastL1TreeInsertProgram
end
