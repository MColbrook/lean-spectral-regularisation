module

public import SpectralRegularisation.Implementation.FastL1MinimumAccumulatorMachineWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCallerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed prefix-minimum program. A complete qualifying left subtree is
queried before descending right; otherwise it descends left. Empty
subtrees stop through their explicit flag. Child addresses use only
2*i+1 and2*i+2, with no per-level decoder or parent arithmetic. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114610 0,.literal 114611 1,.literal 114612 2,.literal 114613 9,.literal 114602 0]

def route : Program := [
  .indexBranchLT 114602 114601 7 21,
  .indexMul 114603 114602 114612 8,.indexAdd 114603 114603 114611 9,
  .indexAdd 114604 114603 114611 10,.indexMul 114606 114603 114613 11,
  .indexAdd 114606 114600 114606 12,.read 15 114606 13,.literal 17 0 14,
  .branchLT 17 15 15 61,.indexAdd 114607 114606 114611 16,.read 16 114607 17,
  .branchLT 14 16 20 18,.indexAdd 114410 114606 114610 19,
  .indexLiteral 114614 1 31,.indexAdd 114602 114603 114610 6,
  .indexMul 114605 114602 114613 22,.indexAdd 114605 114600 114605 23,
  .read 15 114605 24,.literal 17 0 25,.branchLT 17 15 26 61,
  .indexAdd 114607 114605 114611 27,.read 16 114607 28,
  .branchLT 14 16 61 29,.indexAdd 114410 114605 114610 30,.indexLiteral 114614 0 31]

def queryHeader : Program:=code setupAssignments 0++[.literal 12 0 6]++route
def queryCode : Program:=NLAFastL1TopTwoQueryMachine.queryProgram.map
  (relocateInstruction 31 (.copy 0 0 53))
def accumulateCode : Program:=NLAFastL1MinimumAccumulatorMachine.accumulateProgram.map
  (relocateInstruction 53 (.indexBranchLT 114610 114614 60 61))
def finishCode : Program := [.indexAdd 114602 114604 114610 6,.halt]
def prefixProgram : Program:=queryHeader++queryCode++accumulateCode++finishCode

def setupState (s : MachineState) : MachineState :=
  let a:=run setupAssignments s
  {a with pc:=6,registers:=Function.update a.registers 12 0}

def internalReady (s : MachineState) : MachineState :=
  let left:=2*s.indices 114602+1
  let right:=left+1
  let address:=s.indices 114600+9*left
  let f:=Function.update s.indices 114603 (2*s.indices 114602)
  let f:=Function.update f 114603 left
  let f:=Function.update f 114604 right
  let f:=Function.update f 114606 (9*left)
  let f:=Function.update f 114606 address
  let r:=Function.update s.registers 15 (s.memory address)
  {s with pc:=14,indices:=f,registers:=Function.update r 17 0}

def leftBoundary (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114607 (s.indices 114606+1)
  {s with pc:=17,indices:=f,registers:=Function.update s.registers 16 (s.memory (s.indices 114606+1))}

def leafReady (s : MachineState) : MachineState :=
  let address:=s.indices 114600+9*s.indices 114602
  let f:=Function.update s.indices 114605 (9*s.indices 114602)
  let f:=Function.update f 114605 address
  let r:=Function.update s.registers 15 (s.memory address)
  {s with pc:=25,indices:=f,registers:=Function.update r 17 0}

def leafBoundary (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114607 (s.indices 114605+1)
  {s with pc:=28,indices:=f,registers:=Function.update s.registers 16 (s.memory (s.indices 114605+1))}

theorem header_length : queryHeader.length=31:=by simp [queryHeader,code_length,setupAssignments,route]
theorem queryCode_length : queryCode.length=22:=by simp [queryCode,NLAFastL1TopTwoQueryMachine.program_length]
theorem accumulateCode_length : accumulateCode.length=7:=by simp [accumulateCode,NLAFastL1MinimumAccumulatorMachine.program_length]
theorem program_length : prefixProgram.length=62:=by
  simp [prefixProgram,header_length,queryCode_length,accumulateCode_length,finishCode]

theorem query_embed : prefixProgram=embedProgram queryHeader NLAFastL1TopTwoQueryMachine.queryProgram
    (accumulateCode++finishCode) (.copy 0 0 53) := by
  simp [prefixProgram,queryCode,embedProgram,header_length,List.append_assoc]

theorem accumulate_embed : prefixProgram=embedProgram (queryHeader++queryCode)
    NLAFastL1MinimumAccumulatorMachine.accumulateProgram finishCode (.indexBranchLT 114610 114614 60 61) := by
  simp [prefixProgram,accumulateCode,embedProgram,header_length,queryCode_length,List.append_assoc]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute prefixProgram 6 s=some (setupState s) := by
  have h:=code_execute setupAssignments [] ([.literal 12 0 6]++route++queryCode++accumulateCode++finishCode) s hp
  have hSetup : execute prefixProgram 5 s=some (run setupAssignments s):=by
    simpa only [prefixProgram,queryHeader,setupAssignments,List.length_cons,List.length_nil,
      List.nil_append,List.append_assoc] using h
  have hpc : (run setupAssignments s).pc=5:=by simp [run_pc,setupAssignments,hp]
  rw [show 6=5+1 by omega,execute_add,hSetup,Option.bind_some]
  have hFetch : prefixProgram[(run setupAssignments s).pc]?=some (.literal 12 0 6):=by
    rw [hpc]
    rfl
  simp [execute,step,hFetch,setupState]

theorem internal_ready_execute (s : MachineState) (hp : s.pc=7)
    (hOne : s.indices 114611=1) (hTwo : s.indices 114612=2) (hNine : s.indices 114613=9) :
    execute prefixProgram 7 s=some (internalReady s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hOne,hTwo,hNine,
    instruction,internalReady,Nat.mul_comm]

theorem left_boundary_execute (s : MachineState) (hp : s.pc=15) (hOne : s.indices 114611=1) :
    execute prefixProgram 2 s=some (leftBoundary s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hOne,
    instruction,leftBoundary]

theorem leaf_ready_execute (s : MachineState) (hp : s.pc=21) (hNine : s.indices 114613=9) :
    execute prefixProgram 4 s=some (leafReady s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hNine,
    instruction,leafReady,Nat.mul_comm]

theorem leaf_boundary_execute (s : MachineState) (hp : s.pc=26) (hOne : s.indices 114611=1) :
    execute prefixProgram 2 s=some (leafBoundary s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hOne,
    instruction,leafBoundary]

theorem halted (s : MachineState) (hp : s.pc=61) : Halted prefixProgram s := by
  simp [Halted,prefixProgram,queryHeader,code,setupAssignments,route,queryCode,
    NLAFastL1TopTwoQueryMachine.queryProgram,accumulateCode,
    NLAFastL1MinimumAccumulatorMachine.accumulateProgram,finishCode,relocateInstruction,hp,instruction]

end NLAFastL1TreePrefixProgram
end
