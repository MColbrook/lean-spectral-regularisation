module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork
public import SpectralRegularisation.Implementation.RootBatchTinyPoleCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLANodewiseQuotient

def poleTestArgs : List Assignment := [.literal 132648 1,.literal 132649 2,.mul 132650 132649 132752,
  .add 132651 132751 132650,.add 132652 132651 132648,.add 132653 132750 132648]
def poleTestLoad : Program := [.read 0 132750 1,.read 1 132653 2,.read 2 132651 3,.read 3 132652 4,
  .sub 4 0 2 5,.sub 5 1 3 6,.mul 6 4 4 7,.mul 7 5 5 8,.add 8 6 7 9,
  .literal 9 4 10,.mul 10 9 132734 11,.mul 11 10 10 12,.mul 12 8 11 13,.literal 13 1 14,.halt]
def poleTest := sequenceProgram (program poleTestArgs) poleTestLoad

def testLoaded (a : MachineState) : MachineState :=
  {a with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update (a.registers) 0 (a.memory (a.indices 132750))) 1 (a.memory (a.indices 132653))) 2 (a.memory (a.indices 132651))) 3 (a.memory (a.indices 132652))}
def testDif (a : MachineState) : MachineState :=
  let x:=a.registers 0-a.registers 2
  let y:=a.registers 1-a.registers 3
  {a with pc:=9,registers:=Function.update (Function.update (Function.update (Function.update (Function.update (a.registers) 4 (x)) 5 (y)) 6 (x*x)) 7 (y*y)) 8 (x*x+y*y)}
def testFinished (a : MachineState) : MachineState :=
  let p:=4*a.registers 132734
  {a with pc:=14,registers:=Function.update (Function.update (Function.update (Function.update (Function.update (a.registers) 9 (4)) 10 (p)) 11 (p*p)) 12 (a.registers 8*(p*p))) 13 (1)}
def tested (s : MachineState) := relocateState (program poleTestArgs).length
  (testFinished (testDif (testLoaded {run poleTestArgs s with pc:=0})))

theorem pole_test_exec (s : MachineState) (pc : s.pc=0) :
    execute poleTest 21 s=some (tested s) ∧ Halted poleTest (tested s) := by
  obtain ⟨ex,h,_⟩:=program_correct poleTestArgs s pc
  let a:={run poleTestArgs s with pc:=0}
  have x : execute poleTestLoad 4 a=some (testLoaded a):=by simp [execute,step,poleTestLoad,testLoaded,a]
  have y : execute poleTestLoad 5 (testLoaded a)=some (testDif (testLoaded a)):=by
    simp [execute,step,poleTestLoad,testDif,testLoaded]
  have z : execute poleTestLoad 5 (testDif (testLoaded a))=some (testFinished (testDif (testLoaded a))):=by
    simp [execute,step,poleTestLoad,testFinished,testDif]
  have xyz : execute poleTestLoad 14 a=some (testFinished (testDif (testLoaded a))):=by
    rw [show 14=(4+5)+5 by decide,execute_add,execute_add,x,Option.bind_some,y,Option.bind_some];exact z
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex h xyz,halted_sequence _ _ _ (show Halted poleTestLoad _ from rfl)⟩

theorem tested_frames (s : MachineState) :
    (tested s).memory=s.memory ∧ (tested s).indices 31=s.indices 31 ∧
    (∀ q,132700≤q → (tested s).indices q=s.indices q) ∧ (∀ q,132700≤q → (tested s).registers q=s.registers q) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro q h;simp [tested,testFinished,testDif,testLoaded,relocateState,poleTestArgs,run,applyAssignment,destination,value,
      Function.update_of_ne (show q≠132653 by omega),Function.update_of_ne (show q≠132652 by omega),
      Function.update_of_ne (show q≠132651 by omega),Function.update_of_ne (show q≠132650 by omega),
      Function.update_of_ne (show q≠132649 by omega),Function.update_of_ne (show q≠132648 by omega)]
  · intro q h;simp [tested,testFinished,testDif,testLoaded,relocateState,poleTestArgs,run,applyAssignment,
      Function.update_of_ne (show q≠13 by omega),Function.update_of_ne (show q≠12 by omega),Function.update_of_ne (show q≠11 by omega),
      Function.update_of_ne (show q≠10 by omega),Function.update_of_ne (show q≠9 by omega),Function.update_of_ne (show q≠8 by omega),
      Function.update_of_ne (show q≠7 by omega),Function.update_of_ne (show q≠6 by omega),Function.update_of_ne (show q≠5 by omega),
      Function.update_of_ne (show q≠4 by omega),Function.update_of_ne (show q≠3 by omega),Function.update_of_ne (show q≠2 by omega),
      Function.update_of_ne (show q≠1 by omega),Function.update_of_ne (show q≠0 by omega)]

theorem test_matches_distance (s : MachineState) (z pole : ℂ) (T : ℝ) (tp : 0<T)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (scale : s.registers 132734=T) :
    (tested s).registers 12<(tested s).registers 13 ↔ ‖z-pole‖<1/(4*T) := by
  change _<1 ↔ _
  have h : (tested s).registers 12=((z.re-pole.re)^2+(z.im-pole.im)^2)*(4*T)^2:=by
    subst z;subst pole;simp [tested,testFinished,testDif,testLoaded,relocateState,poleTestArgs,run,applyAssignment,
      destination,value,complexWord,poleRowAddr,scale,pow_two]
  rw [h]
  have eq : (z.re-pole.re)^2+(z.im-pole.im)^2=‖z-pole‖^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [pow_two]
  rw [eq,←mul_pow,lt_div_iff₀ (by positivity)]
  simpa only [one_pow] using (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (by positivity)) (show 0≤(1:ℝ) by norm_num))
end NLARootBatch.Packed
end
