module

public import SpectralRegularisation.Implementation.FastL1TreePrefixProgramWork

@[expose] public section

/-! Actual finite branch paths in the fixed prefix program. All exit
states and charged successors are explicit; this is not a supplied path. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixRoute
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1TreePrefixProgram

def leftChild (s : MachineState) : MachineState:=
  {s with pc:=6,indices:=Function.update s.indices 114602 (s.indices 114603+s.indices 114610)}
def rightChild (s : MachineState) : MachineState:=
  {s with pc:=6,indices:=Function.update s.indices 114602 (s.indices 114604+s.indices 114610)}
def queryLeft (s : MachineState) : MachineState:=
  {s with pc:=31,indices:=Function.update (Function.update s.indices 114410
    (s.indices 114606+s.indices 114610)) 114614 1}
def queryLeaf (s : MachineState) : MachineState:=
  {s with pc:=31,indices:=Function.update (Function.update s.indices 114410
    (s.indices 114605+s.indices 114610)) 114614 0}

theorem guard_internal (s : MachineState) (hp : s.pc=6) (h : s.indices 114602<s.indices 114601) :
    execute prefixProgram 1 s=some {s with pc:=7} := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction]

theorem guard_leaf (s : MachineState) (hp : s.pc=6) (h : ¬s.indices 114602<s.indices 114601) :
    execute prefixProgram 1 s=some {s with pc:=21} := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction]

theorem internal_flag (s : MachineState) (hp : s.pc=14) (hZero : s.registers 17=0) :
    execute prefixProgram 1 s=some {s with pc:=if 0<s.registers 15 then 15 else 61} := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hZero,instruction]

theorem leaf_flag (s : MachineState) (hp : s.pc=25) (hZero : s.registers 17=0) :
    execute prefixProgram 1 s=some {s with pc:=if 0<s.registers 15 then 26 else 61} := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,hZero,instruction]

theorem descend_left (s : MachineState) (hp : s.pc=17) (h : s.registers 14<s.registers 16) :
    execute prefixProgram 2 s=some (leftChild s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction,leftChild]

theorem prepare_left_query (s : MachineState) (hp : s.pc=17) (h : ¬s.registers 14<s.registers 16) :
    execute prefixProgram 3 s=some (queryLeft s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction,queryLeft]

theorem leaf_reject (s : MachineState) (hp : s.pc=28) (h : s.registers 14<s.registers 16) :
    execute prefixProgram 1 s=some {s with pc:=61} := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction]

theorem prepare_leaf_query (s : MachineState) (hp : s.pc=28) (h : ¬s.registers 14<s.registers 16) :
    execute prefixProgram 3 s=some (queryLeaf s) := by
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,hp,h,instruction,queryLeaf]

theorem mode_right (s : MachineState)
    (hFetch : prefixProgram[s.pc]?=some (.indexBranchLT 114610 114614 60 61))
    (h : s.indices 114610<s.indices 114614) :
    execute prefixProgram 2 s=some (rightChild s) := by
  rw [show 2=1+1 by omega,execute_add]
  have hStep : execute prefixProgram 1 s=some {s with pc:=60}:=by simp [execute,step,hFetch,h]
  rw [hStep,Option.bind_some]
  simp [execute,step,prefixProgram,queryHeader,code,setupAssignments,route,queryCode,
    NLAFastL1TopTwoQueryMachine.queryProgram,accumulateCode,
    NLAFastL1MinimumAccumulatorMachine.accumulateProgram,finishCode,relocateInstruction,instruction,rightChild]

theorem mode_halt (s : MachineState)
    (hFetch : prefixProgram[s.pc]?=some (.indexBranchLT 114610 114614 60 61))
    (h : ¬s.indices 114610<s.indices 114614) :
    execute prefixProgram 1 s=some {s with pc:=61} := by simp [execute,step,hFetch,h]

end NLAFastL1TreePrefixRoute
end
