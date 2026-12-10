module

public import SpectralRegularisation.Implementation.RootPairScalingQualityWork
public import SpectralRegularisation.Implementation.RootPositiveSquareBisectionExecutionWork

@[expose] public section

/-! Fixed ordinary pair upper-norm and rational normalisation stages.
Original0..3 are saved30..33; c/u/q/flag cache20..26. No sqrt opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def saveProgram : Program := [
  .copy 30 0 1,
  .copy 31 1 2,
  .copy 32 2 3,
  .copy 33 3 4,
  .halt]

def saveState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 30 (r0 0)
  let r2:=Function.update r1 31 (r1 1)
  let r3:=Function.update r2 32 (r2 2)
  let r4:=Function.update r3 33 (r3 3)
  {s with pc:=4,registers:=r4}

def cacheProgram : Program := [
  .copy 20 4 1,
  .copy 21 5 2,
  .copy 22 6 3,
  .copy 23 7 4,
  .copy 24 8 5,
  .copy 25 9 6,
  .copy 26 16 7,
  .halt]

def cacheState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 20 (r0 4)
  let r2:=Function.update r1 21 (r1 5)
  let r3:=Function.update r2 22 (r2 6)
  let r4:=Function.update r3 23 (r3 7)
  let r5:=Function.update r4 24 (r4 8)
  let r6:=Function.update r5 25 (r5 9)
  let r7:=Function.update r6 26 (r6 16)
  {s with pc:=7,registers:=r7}

def feedProgram : Program := [
  .copy 0 25 1,
  .halt]

def feedState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 0 (r0 25)
  {s with pc:=1,registers:=r1}

def zeroFinishProgram : Program := [
  .literal 10 0 1,
  .literal 11 0 2,
  .literal 12 0 3,
  .literal 13 0 4,
  .literal 14 0 5,
  .literal 15 0 6,
  .literal 17 0 7,
  .copy 0 30 8,
  .copy 1 31 9,
  .copy 2 32 10,
  .copy 3 33 11,
  .halt]

def zeroFinishState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 10 (0)
  let r2:=Function.update r1 11 (0)
  let r3:=Function.update r2 12 (0)
  let r4:=Function.update r3 13 (0)
  let r5:=Function.update r4 14 (0)
  let r6:=Function.update r5 15 (0)
  let r7:=Function.update r6 17 (0)
  let r8:=Function.update r7 0 (r7 30)
  let r9:=Function.update r8 1 (r8 31)
  let r10:=Function.update r9 2 (r9 32)
  let r11:=Function.update r10 3 (r10 33)
  {s with pc:=11,registers:=r11}

def positiveFinishProgram : Program := [
  .copy 14 2 1,
  .copy 15 1 2,
  .copy 4 20 3,
  .copy 5 21 4,
  .copy 6 22 5,
  .copy 7 23 6,
  .copy 8 24 7,
  .copy 9 25 8,
  .copy 16 26 9,
  .mul 17 4 14 10,
  .div 10 5 14 11,
  .div 11 6 14 12,
  .div 12 7 14 13,
  .div 13 8 14 14,
  .copy 0 30 15,
  .copy 1 31 16,
  .copy 2 32 17,
  .copy 3 33 18,
  .halt]

def positiveAState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 14 (s.registers 2)
  let r2:=Function.update r1 15 (s.registers 1)
  let r3:=Function.update r2 4 (s.registers 20)
  let r4:=Function.update r3 5 (s.registers 21)
  let r5:=Function.update r4 6 (s.registers 22)
  let r6:=Function.update r5 7 (s.registers 23)
  {s with pc:=6,registers:=r6}

def positiveBState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 8 (s.registers 24)
  let r2:=Function.update r1 9 (s.registers 25)
  let r3:=Function.update r2 16 (s.registers 26)
  let r4:=Function.update r3 17 (s.registers 4*s.registers 14)
  {s with pc:=10,registers:=r4}

def positiveCState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 10 (s.registers 5/s.registers 14)
  let r2:=Function.update r1 11 (s.registers 6/s.registers 14)
  let r3:=Function.update r2 12 (s.registers 7/s.registers 14)
  let r4:=Function.update r3 13 (s.registers 8/s.registers 14)
  {s with pc:=14,registers:=r4}

def positiveDState (s : MachineState) : MachineState :=
  let r0:=s.registers
  let r1:=Function.update r0 0 (s.registers 30)
  let r2:=Function.update r1 1 (s.registers 31)
  let r3:=Function.update r2 2 (s.registers 32)
  let r4:=Function.update r3 3 (s.registers 33)
  {s with pc:=18,registers:=r4}

def positiveFinishState (s : MachineState) : MachineState :=
  positiveDState (positiveCState (positiveBState (positiveAState s)))

theorem positiveA_execute (s : MachineState) (hpc : s.pc=0) :
    execute positiveFinishProgram 6 s=some (positiveAState s) := by
  classical
  simp [execute,step,positiveFinishProgram,positiveAState,hpc]

theorem positiveB_execute (s : MachineState) (hpc : s.pc=6) :
    execute positiveFinishProgram 4 s=some (positiveBState s) := by
  classical
  simp [execute,step,positiveFinishProgram,positiveBState,hpc]

theorem positiveC_execute (s : MachineState) (hpc : s.pc=10) (hUpper : s.registers 14 ≠ 0) :
    execute positiveFinishProgram 4 s=some (positiveCState s) := by
  classical
  simp [execute,step,positiveFinishProgram,positiveCState,hpc,hUpper]

theorem positiveD_execute (s : MachineState) (hpc : s.pc=14) :
    execute positiveFinishProgram 4 s=some (positiveDState s) := by
  classical
  simp [execute,step,positiveFinishProgram,positiveDState,hpc]


theorem save_execute (s : MachineState) (hpc : s.pc=0) :
    execute saveProgram 4 s=some (saveState s) ∧ Halted saveProgram (saveState s) := by
  classical
  simp [execute,step,saveProgram,saveState,hpc,Halted]

theorem cache_execute (s : MachineState) (hpc : s.pc=0) :
    execute cacheProgram 7 s=some (cacheState s) ∧ Halted cacheProgram (cacheState s) := by
  classical
  simp [execute,step,cacheProgram,cacheState,hpc,Halted]

theorem feed_execute (s : MachineState) (hpc : s.pc=0) :
    execute feedProgram 1 s=some (feedState s) ∧ Halted feedProgram (feedState s) := by
  classical
  simp [execute,step,feedProgram,feedState,hpc,Halted]

theorem zeroFinish_execute (s : MachineState) (hpc : s.pc=0) :
    execute zeroFinishProgram 11 s=some (zeroFinishState s) ∧ Halted zeroFinishProgram (zeroFinishState s) := by
  classical
  simp [execute,step,zeroFinishProgram,zeroFinishState,hpc,Halted]

theorem positiveFinish_execute (s : MachineState) (hpc : s.pc=0) (hUpper : s.registers 2 ≠ 0) :
    execute positiveFinishProgram 18 s=some (positiveFinishState s) ∧ Halted positiveFinishProgram (positiveFinishState s) := by
  have hA:=positiveA_execute s hpc
  have hB:=positiveB_execute (positiveAState s) rfl
  have hC:=positiveC_execute (positiveBState (positiveAState s)) rfl
    (by simpa [positiveBState,positiveAState] using hUpper)
  have hD:=positiveD_execute (positiveCState (positiveBState (positiveAState s))) rfl
  constructor
  · change execute positiveFinishProgram (6+(4+(4+4))) s=some (positiveFinishState s)
    rw [execute_add,hA]
    change execute positiveFinishProgram (4+(4+4)) (positiveAState s)=some (positiveFinishState s)
    rw [execute_add,hB]
    change execute positiveFinishProgram (4+4) (positiveBState (positiveAState s))=some (positiveFinishState s)
    rw [execute_add,hC]
    exact hD
  · rfl

end NLARootPairNormalisation
end
