module

public import SpectralRegularisation.Implementation.FastL1RecordMergePassProgramWork

@[expose] public section

/-! One fixed53-entry bottom-up real sorter. Pass width doubles by an
executed index addition and the two ordinary array bases are exchanged by
executed metadata moves. Logarithms appear only in the cost proof. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeSortProgram
open DeterministicSpectralRegularisation NLAFastL1RecordMergePassProgram

def sortPrefix : Program := [
  .indexLiteral 114370 0 1,.indexLiteral 114371 1 2,
  .indexAdd 114350 114310 114370 3,.indexAdd 114352 114311 114370 4,
  .indexAdd 114353 114312 114370 5,.indexLiteral 114351 1 6,
  .indexBranchLT 114351 114350 7 78]

def passCode : Program := passProgram.map
  (relocateInstruction 7 (.indexAdd 114372 114352 114370 75))

def tail : Program := [
  .indexAdd 114352 114353 114370 76,.indexAdd 114353 114372 114370 77,
  .indexAdd 114351 114351 114351 6,.halt]

def sortProgram : Program := sortPrefix++passCode++tail

def readyState (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114370 0
  let f:=Function.update f 114371 1
  let f:=Function.update f 114350 (s.indices 114310)
  let f:=Function.update f 114352 (s.indices 114311)
  let f:=Function.update f 114353 (s.indices 114312)
  {s with pc:=6,indices:=Function.update f 114351 1}

theorem sortPrefix_length : sortPrefix.length=7 := rfl
theorem passCode_length : passCode.length=68 := rfl
theorem sortProgram_length : sortProgram.length=79 := rfl

theorem pass_embed : sortProgram=
    embedProgram sortPrefix passProgram tail (.indexAdd 114372 114352 114370 75) := by
  simp [sortProgram,passCode,embedProgram,sortPrefix_length]

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute sortProgram 6 s=some (readyState s) := by
  simp [execute,step,sortProgram,sortPrefix,readyState,hpc]

theorem guard_true (s : MachineState) (hpc : s.pc=6)
    (h : s.indices 114351 < s.indices 114350) :
    execute sortProgram 1 s=some {s with pc:=7} := by
  simp [execute,step,sortProgram,sortPrefix,hpc,h]

theorem guard_false (s : MachineState) (hpc : s.pc=6)
    (h : ¬s.indices 114351 < s.indices 114350) :
    execute sortProgram 1 s=some {s with pc:=78} := by
  simp [execute,step,sortProgram,sortPrefix,hpc,h]

theorem sort_halted (s : MachineState) (hpc : s.pc=78) : Halted sortProgram s := by
  simp [Halted,sortProgram,sortPrefix,passCode,tail,
    NLAFastL1RecordMergePassProgram.passProgram,NLAFastL1RecordMergePassProgram.header,
    NLAFastL1RecordMergePassProgram.argsCode,NLAFastL1RecordMergePassProgram.mergeCode,
    NLAFastL1RecordMergePassSetup.chunkArgsProgram,NLAFastL1RecordMergeMachine.mergeProgram,hpc]

end NLAFastL1RecordMergeSortProgram
end
