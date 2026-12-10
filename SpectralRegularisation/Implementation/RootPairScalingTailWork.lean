module

public import SpectralRegularisation.Implementation.RootPairScalingFieldsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation

def tailProgram : Program := [
  .branchEQ 4 10 1 7,
  .literal 5 0 2, .literal 6 0 3, .literal 7 0 4,
  .literal 8 0 5, .literal 9 0 6, .literal 16 0 19,
  .div 5 0 4 8, .div 6 1 4 9, .div 7 2 4 10, .div 8 3 4 11,
  .mul 10 5 5 12, .mul 11 6 6 13, .mul 12 7 7 14, .mul 13 8 8 15,
  .add 14 10 11 16, .add 15 12 13 17, .add 9 14 15 18,
  .literal 16 1 19, .halt]

def tailZeroState (s : MachineState) : MachineState :=
  {s with pc:=19,registers:=(Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update s.registers 5 0) 6 0) 7 0) 8 0) 9 0) 16 0)}

def tailPositiveState (s : MachineState) : MachineState :=
  let a:=s.registers 0/s.registers 4
  let b:=s.registers 1/s.registers 4
  let d:=s.registers 2/s.registers 4
  let e:=s.registers 3/s.registers 4
  let r:=Function.update (Function.update (Function.update (Function.update s.registers 5 a) 6 b) 7 d) 8 e
  let r:=Function.update (Function.update (Function.update (Function.update r 10 (a*a)) 11 (b*b)) 12 (d*d)) 13 (e*e)
  let r:=Function.update (Function.update r 14 (a*a+b*b)) 15 (d*d+e*e)
  {s with pc:=19,registers:=Function.update (Function.update r 9 ((a*a+b*b)+(d*d+e*e))) 16 1}

theorem tailProgram_zero (s : MachineState) (hpc : s.pc=0)
    (hz : s.registers 10=0) (hc : s.registers 4=0) :
    execute tailProgram 7 s=some (tailZeroState s) ∧ Halted tailProgram (tailZeroState s) := by
  classical
  simp [execute,step,tailProgram,tailZeroState,hpc,hz,hc,Halted]

theorem tailProgram_positive (s : MachineState) (hpc : s.pc=0)
    (hz : s.registers 10=0) (hc : s.registers 4 ≠ 0) :
    execute tailProgram 13 s=some (tailPositiveState s) ∧ Halted tailProgram (tailPositiveState s) := by
  classical
  simp [execute,step,tailProgram,tailPositiveState,hpc,hz,hc,Halted]

end NLARootPairScaling
end
