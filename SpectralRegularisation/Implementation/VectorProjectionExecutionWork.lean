module

public import SpectralRegularisation.Implementation.VectorProjectionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionExecution
open DeterministicSpectralRegularisation NLAVectorProjectionProgram


def dotReadState (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update (Function.update s.indices 86101 (s.indices 86101+1))
      86102 (s.indices 86102+1)
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 93 (s.memory (s.indices 86101))) 94 (s.memory (s.indices 86101+1)))
      95 (s.memory (s.indices 86102))) 96 (s.memory (s.indices 86102+1))}

def dotReState (s : MachineState) : MachineState :=
  let a := s.registers 93*s.registers 95
  let b := s.registers 94*s.registers 96
  let r := Function.update (Function.update s.registers 97 a) 98 b
  {s with pc:=20,registers:=Function.update (Function.update r 97 (a+b)) 90 (s.registers 90+(a+b))}

def dotImState (s : MachineState) : MachineState :=
  let a := s.registers 93*s.registers 96
  let b := s.registers 94*s.registers 95
  let r := Function.update (Function.update s.registers 97 a) 98 b
  {s with pc:=24,registers:=Function.update (Function.update r 97 (a-b)) 91 (s.registers 91+(a-b))}

def dotNormState (s : MachineState) : MachineState :=
  let a := s.registers 93*s.registers 93
  let b := s.registers 94*s.registers 94
  let r := Function.update (Function.update s.registers 97 a) 98 b
  {s with pc:=28,registers:=Function.update (Function.update r 97 (a+b)) 92 (s.registers 92+(a+b))}

def dotAdvanceState (s : MachineState) : MachineState :=
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update s.indices
      86101 (s.indices 86101+1)) 86102 (s.indices 86102+1)) 86100 (s.indices 86100+1)}

def axpyReadState (s : MachineState) : MachineState :=
  {s with
    pc := 47
    indices := Function.update (Function.update s.indices 86101 (s.indices 86101+1))
      86103 (s.indices 86103+1)
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 93 (s.memory (s.indices 86101))) 94 (s.memory (s.indices 86101+1)))
      95 (s.memory (s.indices 86103))) 96 (s.memory (s.indices 86103+1))}

def axpyReState (s : MachineState) : MachineState :=
  let a := s.registers 90*s.registers 93
  let b := s.registers 91*s.registers 94
  let r := Function.update (Function.update s.registers 97 a) 98 b
  {s with pc:=51,registers:=Function.update (Function.update r 97 (a-b)) 95 (s.registers 95-(a-b))}

def axpyImState (s : MachineState) : MachineState :=
  let a := s.registers 90*s.registers 94
  let b := s.registers 91*s.registers 93
  let r := Function.update (Function.update s.registers 97 a) 98 b
  {s with pc:=55,registers:=Function.update (Function.update r 97 (a+b)) 96 (s.registers 96-(a+b))}

def axpyStoreState (s : MachineState) : MachineState :=
  {s with
    pc := 40
    indices := Function.update (Function.update (Function.update s.indices
      86103 (s.indices 86103-1+2)) 86101 (s.indices 86101+1)) 86100 (s.indices 86100+1)
    memory := Function.update (Function.update s.memory (s.indices 86103-1) (s.registers 95))
      (s.indices 86103-1+1) (s.registers 96)}

theorem dotRead_execution (s : MachineState) (hp : s.pc=10) (hone : s.indices 86105=1) :
    execute projectionProgram 6 s=some (dotReadState s) := by
  simp [execute,step,projectionProgram,hp,hone,dotReadState]

theorem dotRe_execution (s : MachineState) (hp : s.pc=16) :
    execute projectionProgram 4 s=some (dotReState s) := by
  simp [execute,step,projectionProgram,hp,dotReState]

theorem dotIm_execution (s : MachineState) (hp : s.pc=20) :
    execute projectionProgram 4 s=some (dotImState s) := by
  simp [execute,step,projectionProgram,hp,dotImState]

theorem dotNorm_execution (s : MachineState) (hp : s.pc=24) :
    execute projectionProgram 4 s=some (dotNormState s) := by
  simp [execute,step,projectionProgram,hp,dotNormState]

theorem dotAdvance_execution (s : MachineState) (hp : s.pc=28) (hone : s.indices 86105=1) :
    execute projectionProgram 3 s=some (dotAdvanceState s) := by
  simp [execute,step,projectionProgram,hp,hone,dotAdvanceState]

theorem axpyRead_execution (s : MachineState) (hp : s.pc=41) (hone : s.indices 86105=1) :
    execute projectionProgram 6 s=some (axpyReadState s) := by
  simp [execute,step,projectionProgram,hp,hone,axpyReadState]

theorem axpyRe_execution (s : MachineState) (hp : s.pc=47) :
    execute projectionProgram 4 s=some (axpyReState s) := by
  simp [execute,step,projectionProgram,hp,axpyReState]

theorem axpyIm_execution (s : MachineState) (hp : s.pc=51) :
    execute projectionProgram 4 s=some (axpyImState s) := by
  simp [execute,step,projectionProgram,hp,axpyImState]

theorem axpyStore_execution (s : MachineState) (hp : s.pc=55) (hone : s.indices 86105=1) :
    execute projectionProgram 7 s=some (axpyStoreState s) := by
  simp [execute,step,projectionProgram,hp,hone,axpyStoreState,Nat.add_assoc]

theorem dotSetup_execution (s : MachineState) (hp : s.pc=0) :
    execute projectionProgram 9 s=some (dotSetupState s) := by
  simp [execute,step,projectionProgram,hp,dotSetupState]

theorem dotGuard_execution (s : MachineState) (hp : s.pc=9)
    (h : s.indices 86100 < s.indices 86000) :
    execute projectionProgram 1 s=some {s with pc:=10} := by
  simp [execute,step,projectionProgram,hp,h]

theorem dotRound_execution (s : MachineState) (hp : s.pc=10)
    (hone : s.indices 86105=1) :
    execute projectionProgram 21 s=some (dotRoundState s) := by
  let s1 := dotReadState s
  let s2 := dotReState s1
  let s3 := dotImState s2
  let s4 := dotNormState s3
  have e0 := dotRead_execution s hp hone
  have e1 := dotRe_execution s1 rfl
  have e2 := dotIm_execution s2 rfl
  have e3 := dotNorm_execution s3 rfl
  have hOne : s4.indices 86105=1 := by
    simpa [s4,s3,s2,s1,dotNormState,dotImState,dotReState,dotReadState] using hone
  have e4 := dotAdvance_execution s4 rfl hOne
  have e01 := NLAScalarTrialSelector.execute_trans projectionProgram 6 4 s s1 s2 e0 e1
  have e02 := NLAScalarTrialSelector.execute_trans projectionProgram 10 4 s s2 s3 e01 e2
  have e03 := NLAScalarTrialSelector.execute_trans projectionProgram 14 4 s s3 s4 e02 e3
  have e04 := NLAScalarTrialSelector.execute_trans projectionProgram 18 3 s s4
    (dotAdvanceState s4) e03 e4
  have ht : dotAdvanceState s4=dotRoundState s := by
    simp [s4,s3,s2,s1,dotAdvanceState,dotNormState,dotImState,dotReState,dotReadState,
      dotRoundState,Nat.add_assoc]
    funext k
    by_cases h0 : k=86100 <;> by_cases h1 : k=86101 <;> by_cases h2 : k=86102 <;>
      simp [h0,h1,h2]
  rw [ht] at e04
  exact e04

theorem dotExit_execution (s : MachineState) (hp : s.pc=9)
    (h : s.indices 86000 ≤ s.indices 86100) :
    execute projectionProgram 1 s=some {s with pc:=31} := by
  simp [execute,step,projectionProgram,hp,not_lt.mpr h]

/-- Zero denominators take a literal-zero branch, with no division step. -/
theorem quotient_execution (s : MachineState) (hp : s.pc=31)
    (hz : s.registers 104=0) (hn : 0 ≤ s.registers 92) :
    ∃ ticks,execute projectionProgram ticks s=some (quotientState s) ∧ ticks ≤ 4 := by
  by_cases h : 0 < s.registers 92
  · refine ⟨4,?_,by omega⟩
    simp [execute,step,projectionProgram,hp,hz,h,ne_of_gt h,quotientState]
  · have hden : s.registers 92=0 := le_antisymm (le_of_not_gt h) hn
    refine ⟨3,?_,by omega⟩
    simp [execute,step,projectionProgram,hp,hz,hden,quotientState]

theorem axpySetup_execution (s : MachineState) (hp : s.pc=37)
    (hz : s.indices 86104=0) :
    execute projectionProgram 3 s=some (axpySetupState s) := by
  simp [execute,step,projectionProgram,hp,hz,axpySetupState]

theorem axpyGuard_execution (s : MachineState) (hp : s.pc=40)
    (h : s.indices 86100 < s.indices 86000) :
    execute projectionProgram 1 s=some {s with pc:=41} := by
  simp [execute,step,projectionProgram,hp,h]

theorem axpyRound_execution (s : MachineState) (hp : s.pc=41)
    (hone : s.indices 86105=1) :
    execute projectionProgram 21 s=some (axpyRoundState s) := by
  let s1 := axpyReadState s
  let s2 := axpyReState s1
  let s3 := axpyImState s2
  have e0 := axpyRead_execution s hp hone
  have e1 := axpyRe_execution s1 rfl
  have e2 := axpyIm_execution s2 rfl
  have hOne : s3.indices 86105=1 := by
    simpa [s3,s2,s1,axpyImState,axpyReState,axpyReadState] using hone
  have e3 := axpyStore_execution s3 rfl hOne
  have e01 := NLAScalarTrialSelector.execute_trans projectionProgram 6 4 s s1 s2 e0 e1
  have e02 := NLAScalarTrialSelector.execute_trans projectionProgram 10 4 s s2 s3 e01 e2
  have e03 := NLAScalarTrialSelector.execute_trans projectionProgram 14 7 s s3
    (axpyStoreState s3) e02 e3
  have ht : axpyStoreState s3=axpyRoundState s := by
    simp [s3,s2,s1,axpyStoreState,axpyImState,axpyReState,axpyReadState,
      axpyRoundState,Nat.add_assoc]
    funext k
    by_cases h0 : k=86100 <;> by_cases h1 : k=86101 <;> by_cases h2 : k=86103 <;>
      simp [h0,h1,h2]
  rw [ht] at e03
  exact e03

theorem axpyExit_execution (s : MachineState) (hp : s.pc=40)
    (h : s.indices 86000 ≤ s.indices 86100) :
    execute projectionProgram 1 s=some {s with pc:=62} := by
  simp [execute,step,projectionProgram,hp,not_lt.mpr h]

theorem ending_halted (s : MachineState) (hp : s.pc=62) :
    Halted projectionProgram s := by
  simp [Halted,projectionProgram,hp]

end NLAVectorProjectionExecution
end
