module

public import SpectralRegularisation.Implementation.NormBisectionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLANormBisectionExecution
open DeterministicSpectralRegularisation NLANormBisectionAlgebra NLANormBisectionProgram

def programState (s : MachineState) : MachineState :=
  finalState (roundState 20 (roundState 14 (roundState 8 (initialState s))))

theorem program_execution (s : MachineState) (hp : s.pc=0) :
    execute bisectionProgram 18 s=some (programState s) := by
  let a:=initialState s
  let b:=roundState 8 a
  let c:=roundState 14 b
  let d:=roundState 20 c
  have ha : a.registers 7=2 := by simp [a,initialState]
  have hb : b.registers 7=2 := (round_two 8 a).trans ha
  have hc : c.registers 7=2 := (round_two 14 b).trans hb
  have e0:=initial_execution s hp
  have e1:=round_execution 2 8 a (Or.inl ⟨rfl,rfl⟩) rfl ha
  have e2:=round_execution 8 14 b (Or.inr (Or.inl ⟨rfl,rfl⟩)) rfl hb
  have e3:=round_execution 14 20 c (Or.inr (Or.inr ⟨rfl,rfl⟩)) rfl hc
  have e4:=final_execution d rfl
  change execute bisectionProgram (2+(5+(5+(5+1)))) s=some (finalState d)
  rw [execute_add,e0,Option.bind_some,execute_add,e1,Option.bind_some,
    execute_add,e2,Option.bind_some,execute_add,e3,Option.bind_some]
  exact e4

theorem program_pair (s : MachineState) :
    ((programState s).registers 3,(programState s).registers 1)=threeSteps (s.registers 0) (s.registers 1) := by
  let a:=initialState s
  let b:=roundState 8 a
  let c:=roundState 14 b
  let d:=roundState 20 c
  have ia : a.registers 0=s.registers 0 := by simp [a,initialState]
  have ib : b.registers 0=s.registers 0 := (round_input 8 a).trans ia
  have ic : c.registers 0=s.registers 0 := (round_input 14 b).trans ib
  have pa : (a.registers 3,a.registers 1)=(s.registers 1/2,s.registers 1) := by simp [a,initialState]
  have pb : (b.registers 3,b.registers 1)=halfStep (s.registers 0) (s.registers 1/2,s.registers 1) := by
    rw [show (b.registers 3,b.registers 1)=halfStep (a.registers 0) (a.registers 3,a.registers 1) from round_pair 8 a,ia,pa]
  have pc : (c.registers 3,c.registers 1)=halfStep (s.registers 0) (halfStep (s.registers 0) (s.registers 1/2,s.registers 1)) := by
    rw [show (c.registers 3,c.registers 1)=halfStep (b.registers 0) (b.registers 3,b.registers 1) from round_pair 14 b,ib,pb]
  have pd : (d.registers 3,d.registers 1)=threeSteps (s.registers 0) (s.registers 1) := by
    rw [show (d.registers 3,d.registers 1)=halfStep (c.registers 0) (c.registers 3,c.registers 1) from round_pair 20 c,ic,pc]
    rfl
  change ((finalState d).registers 3,(finalState d).registers 1)=_
  simpa [finalState] using pd

theorem program_input (s : MachineState) : (programState s).registers 0=s.registers 0 := by
  simp only [programState,finalState]
  simp only [Function.update_of_ne (by decide : (0:ℕ)≠2),round_input]
  simp [initialState]

theorem program_square (s : MachineState) : (programState s).registers 2=((programState s).registers 1)^2 := by
  simp [programState,finalState]

end NLANormBisectionExecution
