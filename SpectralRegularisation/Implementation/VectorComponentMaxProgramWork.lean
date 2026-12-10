module

public import SpectralRegularisation.Implementation.VectorComponentMaxAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorComponentMaxProgram
open DeterministicSpectralRegularisation NLAVectorComponentMax

def maxProgram : Program := [
  .indexLiteral 59500 0 1,.indexLiteral 59504 1 2,.indexLiteral 59505 2 3,
  .indexMul 59502 59002 59505 4,.indexAdd 59501 59001 59500 5,
  .literal 70 0 6,.literal 71 0 7,.literal 76 0 8,
  .indexBranchLT 59500 59000 9 22,
  .read 72 59501 10,.mul 73 72 72 11,.branchLT 71 73 12 14,
  .copy 70 72 13,.copy 71 73 14,
  .indexAdd 59503 59501 59504 15,.read 74 59503 16,.mul 75 74 74 17,
  .branchLT 71 75 18 20,.copy 70 74 19,.copy 71 75 20,
  .indexAdd 59501 59501 59502 21,.indexAdd 59500 59500 59504 8,
  .branchLT 70 76 23 24,.sub 70 76 70 24,.mul 71 70 70 25,.halt]

def setupState (s : MachineState) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 59500 0) 59504 1) 59505 2)
      59502 (2*s.indices 59002)) 59501 (s.indices 59001)
    registers := Function.update (Function.update (Function.update s.registers 70 0) 71 0) 76 0}

def reState (s : MachineState) : MachineState :=
  let re:=s.memory (s.indices 59501)
  let registers:=Function.update (Function.update s.registers 72 re) 73 (re^2)
  let registers:=if s.registers 71 < re^2 then
    Function.update (Function.update registers 70 re) 71 (re^2) else registers
  {s with pc := 14,registers := registers}

def imState (s : MachineState) : MachineState :=
  let im:=s.memory (s.indices 59501+1)
  let registers:=Function.update (Function.update s.registers 74 im) 75 (im^2)
  let registers:=if s.registers 71 < im^2 then
    Function.update (Function.update registers 70 im) 71 (im^2) else registers
  {s with
    pc := 20
    registers := registers
    indices := Function.update s.indices 59503 (s.indices 59501+1)}

def advanceState (s : MachineState) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update s.indices 59501
      (s.indices 59501+s.indices 59502)) 59500 (s.indices 59500+1)}

def endingState (s : MachineState) : MachineState :=
  {s with
    pc := 25
    registers := Function.update (Function.update s.registers 70 |s.registers 70|)
      71 ((s.registers 70)^2)}

theorem maxProgram_length : maxProgram.length=26 := rfl

theorem setup_execution (s : MachineState) (hp : s.pc=0) :
    execute maxProgram 8 s=some (setupState s) := by
  simp [execute,step,maxProgram,hp,setupState,Nat.mul_comm]

theorem guard_execution (s : MachineState) (hp : s.pc=8)
    (h : s.indices 59500 < s.indices 59000) :
    execute maxProgram 1 s=some {s with pc:=9} := by
  simp [execute,step,maxProgram,hp,h]

theorem re_execution (s : MachineState) (hp : s.pc=9) :
    ∃t,execute maxProgram t s=some (reState s) ∧ t ≤ 5 := by
  by_cases h : s.registers 71 < (s.memory (s.indices 59501))^2
  · simp only [pow_two] at h
    refine ⟨5,?_,by omega⟩
    simp [execute,step,maxProgram,hp,reState,pow_two,h]
  · simp only [pow_two] at h
    refine ⟨3,?_,by omega⟩
    simp [execute,step,maxProgram,hp,reState,pow_two,h]

theorem im_execution (s : MachineState) (hp : s.pc=14) (hone : s.indices 59504=1) :
    ∃t,execute maxProgram t s=some (imState s) ∧ t ≤ 6 := by
  by_cases h : s.registers 71 < (s.memory (s.indices 59501+1))^2
  · simp only [pow_two] at h
    refine ⟨6,?_,by omega⟩
    simp [execute,step,maxProgram,hp,hone,imState,pow_two,h]
  · simp only [pow_two] at h
    refine ⟨4,?_,by omega⟩
    simp [execute,step,maxProgram,hp,hone,imState,pow_two,h]

theorem advance_execution (s : MachineState) (hp : s.pc=20) (hone : s.indices 59504=1) :
    execute maxProgram 2 s=some (advanceState s) := by
  simp [execute,step,maxProgram,hp,hone,advanceState]

theorem ending_execution (s : MachineState) (hp : s.pc=8)
    (h : s.indices 59000 ≤ s.indices 59500) (hzero : s.registers 76=0) :
    ∃t,execute maxProgram t s=some (endingState s) ∧ t ≤ 4 := by
  by_cases hs : s.registers 70 < 0
  · refine ⟨4,?_,by omega⟩
    simp [execute,step,maxProgram,hp,hzero,not_lt.mpr h,hs,endingState,abs_of_neg hs,pow_two]
  · refine ⟨3,?_,by omega⟩
    simp [execute,step,maxProgram,hp,hzero,not_lt.mpr h,hs,endingState,abs_of_nonneg (le_of_not_gt hs),pow_two]

theorem ending_halted (s : MachineState) : Halted maxProgram (endingState s) := by
  simp [Halted,endingState,maxProgram]

end NLAVectorComponentMaxProgram
