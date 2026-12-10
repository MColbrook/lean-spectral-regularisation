module

public import SpectralRegularisation.Implementation.FastL1TreeZeroWork
public import SpectralRegularisation.Implementation.FastL1TreeLeafLoopProgramWork
public import SpectralRegularisation.Implementation.FastL1TreeParentLoopProgramWork

@[expose] public section

/-! Fixed91-instruction constructor: actual full-arena zeroing, valid-leaf
copy, then descending parent propagation. All allocator/count preparation
and both caller-return instructions are actual charged code. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeConstructorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 114496 2,.literal 114497 1,.literal 114498 9,
  .mul 114450 114481 114496,.sub 114450 114450 114497,
  .mul 114450 114450 114498,.literal 114499 0,.add 114451 114483 114499]

def constructorHeader : Program:=code setupAssignments 0
def zeroCode : Program:=NLAFastL1TreeZero.treeZeroProgram.map
  (relocateInstruction 8 (.copy 0 0 31))
def leafCode : Program:=NLAFastL1TreeLeafLoopProgram.leafLoopProgram.map
  (relocateInstruction 31 (.copy 0 0 55))
def parentCode : Program:=NLAFastL1TreeParentLoopProgram.parentLoopProgram.map
  (relocateInstruction 55 .halt)
def constructorProgram : Program:=constructorHeader++zeroCode++leafCode++parentCode

theorem header_length : constructorHeader.length=8:=by simp [constructorHeader,code_length,setupAssignments]
theorem zeroCode_length : zeroCode.length=23:=by simp [zeroCode,NLAFastL1TreeZero.program_length]
theorem leafCode_length : leafCode.length=24:=by simp [leafCode,NLAFastL1TreeLeafLoopProgram.program_length]
theorem program_length : constructorProgram.length=91:=by
  simp [constructorProgram,header_length,zeroCode_length,leafCode_length,parentCode,
    NLAFastL1TreeParentLoopProgram.program_length]

theorem zero_embed : constructorProgram=embedProgram constructorHeader NLAFastL1TreeZero.treeZeroProgram
    (leafCode++parentCode) (.copy 0 0 31) := by
  simp [constructorProgram,zeroCode,embedProgram,header_length,List.append_assoc]

theorem leaf_embed : constructorProgram=embedProgram (constructorHeader++zeroCode)
    NLAFastL1TreeLeafLoopProgram.leafLoopProgram parentCode (.copy 0 0 55) := by
  simp [constructorProgram,leafCode,embedProgram,header_length,zeroCode_length,List.append_assoc]

theorem parent_embed : constructorProgram=embedProgram (constructorHeader++zeroCode++leafCode)
    NLAFastL1TreeParentLoopProgram.parentLoopProgram [] .halt := by
  simp [constructorProgram,parentCode,embedProgram,header_length,zeroCode_length,leafCode_length,List.append_assoc]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute constructorProgram 8 s=some (run setupAssignments s) := by
  have h:=code_execute setupAssignments [] (zeroCode++leafCode++parentCode) s hp
  simpa only [constructorProgram,constructorHeader,setupAssignments,List.length_cons,List.length_nil,
    List.nil_append,List.append_assoc] using h

theorem zero_return_execute (s : MachineState)
    (hFetch : constructorProgram[s.pc]?=some (.copy 0 0 31)) :
    execute constructorProgram 1 s=some {s with pc:=31} := by
  simp [execute,step,hFetch]

theorem leaf_return_execute (s : MachineState)
    (hFetch : constructorProgram[s.pc]?=some (.copy 0 0 55)) :
    execute constructorProgram 1 s=some {s with pc:=55} := by
  simp [execute,step,hFetch]

theorem setup_values (P treeBase : ℕ) (s : MachineState)
    (hP : s.indices 114481=P) (hT : s.indices 114483=treeBase) :
    (run setupAssignments s).indices 114450=9*(2*P-1) ∧
    (run setupAssignments s).indices 114451=treeBase := by
  simp [setupAssignments,run,applyAssignment,destination,value,hP,hT,Nat.mul_comm]

theorem setup_index_frame (s : MachineState) (i : ℕ)
    (hi : i<114450 ∨ (114452 ≤ i ∧ i<114496) ∨ 114500 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha;simp [setupAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega

end NLAFastL1TreeConstructorProgram
end
