module

public import SpectralRegularisation.Implementation.RootSeedClippingSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation

def iterationTicks (s : MachineState) : ℕ :=
  if Complex.normSq (cellAt s.memory (s.indices 48804)) < (s.registers 88)^2 then 13 else 11

def iterationState (s : MachineState) : MachineState :=
  let a:=s.indices 48804
  let x:=s.memory a
  let y:=s.memory (a+1)
  let r:=Function.update s.registers 0 x
  let r:=Function.update r 1 y
  let r:=Function.update r 2 (x*x)
  let r:=Function.update r 3 (y*y)
  let r:=Function.update r 2 (x*x+y*y)
  let i:=Function.update s.indices 48805 (s.indices 48802+1)
  let i:=Function.update i 48806 (a+1)
  let i:=Function.update i 48804 (a+s.indices 48803)
  let i:=Function.update i 48802 (s.indices 48802+1)
  {s with pc:=9,registers:=r,indices:=i,memory:=clipWrite s.memory a (s.registers 88)}

def haltedState (s : MachineState) : MachineState :=
  {s with pc:=22,indices:=Function.update s.indices 48805 (s.indices 48802+1)}

def captureState (s : MachineState) : MachineState :=
  let a:=s.indices 48804
  let x:=s.memory a
  let y:=s.memory (a+1)
  let r:=Function.update s.registers 0 x
  let r:=Function.update r 1 y
  let r:=Function.update r 2 (x*x)
  let r:=Function.update r 3 (y*y)
  let r:=Function.update r 2 (x*x+y*y)
  let i:=Function.update s.indices 48805 (s.indices 48802+1)
  let i:=Function.update i 48806 (a+1)
  {s with pc:=17,registers:=r,indices:=i}

def finishTicks (s : MachineState) : ℕ := if s.registers 2 < s.registers 4 then 5 else 3

def finishState (s : MachineState) : MachineState :=
  let m:=if s.registers 2 < s.registers 4 then
    Function.update (Function.update s.memory (s.indices 48804) (s.registers 88)) (s.indices 48806) (s.registers 5)
    else s.memory
  let i:=Function.update s.indices 48804 (s.indices 48804+s.indices 48803)
  let i:=Function.update i 48802 (s.indices 48802+s.indices 48800)
  {s with pc:=9,indices:=i,memory:=m}

theorem capture_execute (s : MachineState) (hpc : s.pc=9) (hone : s.indices 48800=1)
    (hactive : s.indices 48802+1 < s.indices 0) :
    execute clipProgram 8 s=some (captureState s) := by
  simp [execute,step,clipProgram,captureState,hpc,hone,hactive]

theorem finish_execute (s : MachineState) (hpc : s.pc=17) :
    execute clipProgram (finishTicks s) s=some (finishState s) := by
  by_cases hc : s.registers 2 < s.registers 4  <;>
    simp [finishTicks,hc,execute,step,clipProgram,finishState,hpc]

theorem finish_capture_eq (s : MachineState) (hone : s.indices 48800=1) (hzero : s.registers 5=0)
    (hthreshold : s.registers 4=(s.registers 88)^2) :
    finishState (captureState s)=iterationState s := by
  simp [finishState,captureState,iterationState,clipWrite,cellAt,Complex.normSq_apply,pow_two,
    hone,hzero,hthreshold]

theorem finish_capture_ticks (s : MachineState) (hthreshold : s.registers 4=(s.registers 88)^2) :
    8+finishTicks (captureState s)=iterationTicks s := by
  by_cases hc : s.memory (s.indices 48804)*s.memory (s.indices 48804)+
      s.memory (s.indices 48804+1)*s.memory (s.indices 48804+1) < s.registers 88*s.registers 88  <;>
    simp [finishTicks,captureState,iterationTicks,cellAt,Complex.normSq_apply,pow_two,hthreshold,hc]

theorem iteration_execute (s : MachineState) (hpc : s.pc=9)
    (hone : s.indices 48800=1) (hzero : s.registers 5=0)
    (hthreshold : s.registers 4=(s.registers 88)^2) (hactive : s.indices 48802+1 < s.indices 0) :
    execute clipProgram (iterationTicks s) s=some (iterationState s) := by
  have he:=NLARootComplexPairMix.execute_join (capture_execute s hpc hone hactive)
    (finish_execute (captureState s) rfl)
  rw [finish_capture_eq s hone hzero hthreshold,finish_capture_ticks s hthreshold] at he
  exact he

theorem halted_execute (s : MachineState) (hpc : s.pc=9) (hone : s.indices 48800=1)
    (hstop : ¬s.indices 48802+1 < s.indices 0) :
    execute clipProgram 2 s=some (haltedState s) ∧ Halted clipProgram (haltedState s) := by
  constructor
  · simp [execute,step,clipProgram,haltedState,hpc,hone,hstop]
  · simp [Halted,clipProgram,haltedState]

theorem iteration_values (s : MachineState) :
    (iterationState s).indices 48802=s.indices 48802+1 ∧
    (iterationState s).indices 48804=s.indices 48804+s.indices 48803 ∧
    (iterationState s).memory=clipWrite s.memory (s.indices 48804) (s.registers 88) := by
  simp [iterationState]

theorem iteration_frame (s : MachineState) :
    (∀r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → (iterationState s).registers r=s.registers r) ∧
    (∀i, i ≠ 48802 → i ≠ 48804 → i ≠ 48805 → i ≠ 48806 → (iterationState s).indices i=s.indices i) := by
  constructor
  · intro r h0 h1 h2 h3
    simp [iterationState,Function.update_apply,h0,h1,h2,h3]
  · intro i h2 h4 h5 h6
    simp [iterationState,Function.update_apply,h2,h4,h5,h6]

theorem halted_frame (s : MachineState) :
    (haltedState s).memory=s.memory ∧ (haltedState s).registers=s.registers ∧
    (∀i, i ≠ 48805 → (haltedState s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [haltedState,Function.update_apply,hi]

theorem iteration_ticks_bound (s : MachineState) : iterationTicks s ≤ 13 := by
  unfold iterationTicks
  split  <;> omega

end NLARootSeedClippingMachine
end
