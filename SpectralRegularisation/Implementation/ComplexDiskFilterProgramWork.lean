module

public import SpectralRegularisation

@[expose] public section

/-! AI fixed squared-distance stable filter program. This module only freezes
the code/setup/static frames; whole execution and its charged bound follow. -/
noncomputable section
namespace NLAComplexDiskFilterProgram
open DeterministicSpectralRegularisation

/-- Inputs: count0, source15, destination16, centre reals8/9, radius10.
Output count1. Only Nat1..7 and real0..7 are scratch. -/
def filterProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 0 2,
  .indexLiteral 3 1 3,
  .indexLiteral 4 2 4,
  .indexAdd 5 15 2 5,
  .indexAdd 6 16 2 6,
  .mul 7 10 10 7,
  .indexBranchLT 2 0 8 24,
  .read 0 5 9,
  .indexAdd 7 5 3 10,
  .read 1 7 11,
  .sub 2 0 8 12,
  .sub 3 1 9 13,
  .mul 4 2 2 14,
  .mul 5 3 3 15,
  .add 6 4 5 16,
  .branchLT 7 6 22 17,
  .write 6 0 18,
  .indexAdd 6 6 3 19,
  .write 6 1 20,
  .indexAdd 6 6 3 21,
  .indexAdd 1 1 3 22,
  .indexAdd 5 5 4 23,
  .indexAdd 2 2 3 7,
  .halt]

theorem filterProgram_length : filterProgram.length=25 := by decide
theorem filterProgram_guard : filterProgram[7]?=some (.indexBranchLT 2 0 8 24) := by rfl
theorem filterProgram_increment : filterProgram[23]?=some (.indexAdd 2 2 3 7) := by rfl
theorem filterProgram_halt : filterProgram[24]?=some .halt := by rfl
theorem filterProgram_index_writes : programIndexWritesBelow filterProgram 8 := by
  unfold programIndexWritesBelow; decide
theorem filterProgram_keeps_count : programKeepsIndex filterProgram 0 := by
  unfold programKeepsIndex; decide
theorem filterProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow filterProgram 8 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination
  decide

def setupState (s : MachineState) : MachineState :=
  {s with
    pc:=7
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 0) 2 0) 3 1) 4 2) 5 (s.indices 15)) 6 (s.indices 16)
    registers:=Function.update s.registers 7 (s.registers 10*s.registers 10)}

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute filterProgram 7 s=some (setupState s) := by
  simp [execute,step,filterProgram,hpc,setupState]

end NLAComplexDiskFilterProgram
end
