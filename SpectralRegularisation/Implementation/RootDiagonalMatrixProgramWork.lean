module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! A fixed raw-vector to diagonal-matrix program. The existing checked
zero-word kernel initializes every output word; the new counted loop then
reads the original complex values and writes the diagonal, including zeros.
All newly allocated natural scratch is in 46000..46012. The unchanged zero
kernel also uses its ordinary low temporary indices 0..3 and real0.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootDiagonalMatrix
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def cacheAssignments : List NLANaturalIndexCode.Assignment := [
  .literal 46003 0,.literal 46005 2,
  .add 46000 0 46003,.add 46001 15 46003,.add 46002 16 46003,
  .mul 46010 0 0,.mul 46010 46010 46005,.add 0 46010 46003]

def writeProgram : Program := [
  .indexLiteral 46003 0 1,
  .indexLiteral 46004 1 2,
  .indexLiteral 46005 2 3,
  .indexAdd 46006 46003 46003 4,
  .indexAdd 46007 46001 46003 5,
  .indexAdd 46008 46002 46003 6,
  .indexAdd 46009 46000 46004 7,
  .indexMul 46009 46009 46005 8,
  .indexAdd 0 46000 46003 9,
  .indexAdd 15 46001 46003 10,
  .indexAdd 16 46002 46003 11,
  .indexBranchLT 46006 46000 12 21,
  .read 0 46007 13,
  .indexAdd 46011 46007 46004 14,
  .read 1 46011 15,
  .write 46008 0 16,
  .indexAdd 46012 46008 46004 17,
  .write 46012 1 18,
  .indexAdd 46007 46007 46005 19,
  .indexAdd 46008 46008 46009 20,
  .indexAdd 46006 46006 46004 11,
  .indexAdd 17 46002 46010 22,
  .halt]

def diagonalProgram : Program :=
  sequenceProgram (NLANaturalIndexCode.program cacheAssignments)
    (sequenceProgram NLAZeroWordArray.zeroProgram writeProgram)

def writeReady (s : MachineState) : MachineState :=
  let i0:=Function.update s.indices 46003 0
  let i1:=Function.update i0 46004 1
  let i2:=Function.update i1 46005 2
  let i3:=Function.update i2 46006 0
  let i4:=Function.update i3 46007 (s.indices 46001)
  let i5:=Function.update i4 46008 (s.indices 46002)
  let i6:=Function.update i5 46009 (2*(s.indices 46000+1))
  let i7:=Function.update i6 0 (s.indices 46000)
  let i8:=Function.update i7 15 (s.indices 46001)
  let i9:=Function.update i8 16 (s.indices 46002)
  {s with pc:=11,indices:=i9}

def writeBody (s : MachineState) : MachineState :=
  {s with
    pc:=20
    indices:=Function.update (Function.update (Function.update (Function.update
      s.indices 46011 (s.indices 46007+1)) 46012 (s.indices 46008+1))
      46007 (s.indices 46007+2)) 46008 (s.indices 46008+s.indices 46009)
    registers:=Function.update (Function.update s.registers 0 (s.memory (s.indices 46007)))
      1 (s.memory (s.indices 46007+1))
    memory:=Function.update (Function.update s.memory (s.indices 46008)
      (s.memory (s.indices 46007))) (s.indices 46008+1) (s.memory (s.indices 46007+1))}

def writeFinish (s : MachineState) : MachineState :=
  {s with pc:=22,indices:=Function.update s.indices 17 (s.indices 46002+s.indices 46010)}

theorem cacheAssignments_length : cacheAssignments.length=8 := by decide

theorem writeProgram_length : writeProgram.length=23 := by decide

theorem writeProgram_guard : writeProgram[11]?=some (.indexBranchLT 46006 46000 12 21) := by rfl

theorem writeProgram_increment : writeProgram[20]?=some (.indexAdd 46006 46006 46004 11) := by rfl

theorem writeReady_execute (s : MachineState) (hp : s.pc=0) :
    execute writeProgram 11 s=some (writeReady s) := by
  simp [execute,step,writeProgram,hp,writeReady,Nat.mul_comm]

theorem writeBody_execute (s : MachineState) (hp : s.pc=12)
    (hOne : s.indices 46004=1) (hTwo : s.indices 46005=2) :
    execute writeProgram 8 s=some (writeBody s) := by
  simp [execute,step,writeProgram,hp,hOne,hTwo,writeBody]

theorem writeFinish_execute (s : MachineState) (hp : s.pc=21) :
    execute writeProgram 1 s=some (writeFinish s) := by
  simp [execute,step,writeProgram,hp,writeFinish]

theorem writeFinish_halted (s : MachineState) : Halted writeProgram (writeFinish s) := by rfl

theorem writeProgram_index_writes : programIndexWritesBelow writeProgram 46100 := by
  unfold programIndexWritesBelow; decide

theorem writeProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow writeProgram 2 := by
  unfold NLARealRegisterFrames.programRealWritesBelow NLARealRegisterFrames.registerDestination
  decide

end NLARootDiagonalMatrix
end
