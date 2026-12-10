module

public import SpectralRegularisation.Implementation.RealMergePassProgramWork

@[expose] public section

/-! One fixed53-entry bottom-up real sorter. Pass width doubles by an
executed index addition and the two ordinary array bases are exchanged by
executed metadata moves. Logarithms appear only in the cost proof. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeSortProgram
open DeterministicSpectralRegularisation NLARealMergePassProgram

def sortPrefix : Program := [
  .indexLiteral 5014 0 1,.indexLiteral 5015 1 2,
  .indexAdd 5000 0 5014 3,.indexAdd 5002 15 5014 4,
  .indexAdd 5003 16 5014 5,.indexLiteral 5001 1 6,
  .indexBranchLT 5001 5000 7 52]

def passCode : Program := passProgram.map
  (relocateInstruction 7 (.indexAdd 5016 5002 5014 49))

def tail : Program := [
  .indexAdd 5002 5003 5014 50,.indexAdd 5003 5016 5014 51,
  .indexAdd 5001 5001 5001 6,.halt]

def sortProgram : Program := sortPrefix++passCode++tail

def readyState (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 5014 0
  let f:=Function.update f 5015 1
  let f:=Function.update f 5000 (s.indices 0)
  let f:=Function.update f 5002 (s.indices 15)
  let f:=Function.update f 5003 (s.indices 16)
  {s with pc:=6,indices:=Function.update f 5001 1}

theorem sortPrefix_length : sortPrefix.length=7 := rfl
theorem passCode_length : passCode.length=42 := rfl
theorem sortProgram_length : sortProgram.length=53 := rfl

theorem pass_embed : sortProgram=
    embedProgram sortPrefix passProgram tail (.indexAdd 5016 5002 5014 49) := by
  simp [sortProgram,passCode,embedProgram,sortPrefix_length]

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute sortProgram 6 s=some (readyState s) := by
  simp [execute,step,sortProgram,sortPrefix,readyState,hpc]

theorem guard_true (s : MachineState) (hpc : s.pc=6)
    (h : s.indices 5001 < s.indices 5000) :
    execute sortProgram 1 s=some {s with pc:=7} := by
  simp [execute,step,sortProgram,sortPrefix,hpc,h]

theorem guard_false (s : MachineState) (hpc : s.pc=6)
    (h : ¬s.indices 5001 < s.indices 5000) :
    execute sortProgram 1 s=some {s with pc:=52} := by
  simp [execute,step,sortProgram,sortPrefix,hpc,h]

theorem sort_halted (s : MachineState) (hpc : s.pc=52) : Halted sortProgram s := by
  simp [Halted,sortProgram,sortPrefix,passCode,tail,
    NLARealMergePassProgram.passProgram,NLARealMergePassProgram.header,
    NLARealMergePassProgram.argsCode,NLARealMergePassProgram.mergeCode,
    NLARealMergePassSetup.chunkArgsProgram,NLARealMergeMachine.mergeProgram,hpc]

end NLARealMergeSortProgram
end
