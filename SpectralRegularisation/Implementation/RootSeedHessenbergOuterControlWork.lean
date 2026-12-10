module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

def outerInitialState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 48600 1
  let i:=Function.update i 48601 2
  let i:=Function.update i 19 0
  let i:=Function.update i 20 1
  let i:=Function.update i 21 2
  {s with pc:=if 2<s.indices 0 then 6 else outerHaltPc,indices:=i}

def outerControlTicks (s : MachineState) : ℕ := if s.indices 21+1<s.indices 0 then 2 else 6

def outerControlState (s : MachineState) : MachineState :=
  let i:=Function.update s.indices 21 (s.indices 21+1)
  if s.indices 21+1<s.indices 0 then {s with pc:=6,indices:=i} else
    let i:=Function.update i 19 (s.indices 19+1)
    let i:=Function.update i 20 (s.indices 19+2)
    let i:=Function.update i 21 (s.indices 19+3)
    {s with pc:=if s.indices 19+3<s.indices 0 then 6 else outerHaltPc,indices:=i}

theorem outer_initial_execute (s : MachineState) (hpc : s.pc=0) :
    execute outerProgram 6 s=some (outerInitialState s) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=outerProgram_header
  simp [execute,step,hpc,h0,h1,h2,h3,h4,h5,outerInitialState,Function.update_apply]

theorem outer_initial_values (s : MachineState) :
    (outerInitialState s).indices 0=s.indices 0 ∧
    (outerInitialState s).indices 15=s.indices 15 ∧
    (outerInitialState s).indices 16=s.indices 16 ∧
    (outerInitialState s).indices 17=s.indices 17 ∧
    (outerInitialState s).indices 18=s.indices 18 ∧
    (outerInitialState s).indices 19=0 ∧
    (outerInitialState s).indices 20=1 ∧
    (outerInitialState s).indices 21=2 ∧
    (outerInitialState s).indices 48600=1 ∧
    (outerInitialState s).indices 48601=2 := by
  simp [outerInitialState,Function.update_apply]

theorem outer_initial_frame (s : MachineState) :
    (outerInitialState s).memory=s.memory ∧ (outerInitialState s).registers=s.registers ∧
    (∀i, 48602 ≤ i → (outerInitialState s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [outerInitialState,Function.update_apply,show i ≠ 19 by omega,show i ≠ 20 by omega,
    show i ≠ 21 by omega,show i ≠ 48600 by omega,show i ≠ 48601 by omega]

theorem outer_return_execute (s : MachineState)
    (hstop : outerProgram[s.pc]?=some (.copy 0 0 outerAfterBase)) :
    execute outerProgram 1 s=some {s with pc:=outerAfterBase} := by
  simp [execute,step,hstop]

theorem outer_control_execute (s : MachineState) (hpc : s.pc=outerAfterBase)
    (hone : s.indices 48600=1) (htwo : s.indices 48601=2) :
    execute outerProgram (outerControlTicks s) s=some (outerControlState s) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=outerProgram_control
  by_cases hq : s.indices 21+1<s.indices 0
  · simp [outerControlTicks,hq,execute,step,hpc,h0,h1,outerControlState,
      hone,htwo,Function.update_apply]
  · simp [outerControlTicks,hq,execute,step,hpc,h0,h1,h2,h3,h4,h5,outerControlState,
      hone,htwo,Function.update_apply,Nat.add_assoc]

theorem outer_control_frame (s : MachineState) :
    (outerControlState s).memory=s.memory ∧ (outerControlState s).registers=s.registers ∧
    (∀i, i ≠ 19 → i ≠ 20 → i ≠ 21 → (outerControlState s).indices i=s.indices i) := by
  refine ⟨?_,?_,?_⟩
  · unfold outerControlState;split <;> rfl
  · unfold outerControlState;split <;> rfl
  · intro i h19 h20 h21
    by_cases hq : s.indices 21+1<s.indices 0 <;>
      simp [outerControlState,hq,Function.update_apply,h19,h20,h21]

theorem outer_control_values (s : MachineState) :
    (outerControlState s).indices 19=(if s.indices 21+1<s.indices 0 then s.indices 19 else s.indices 19+1) ∧
    (outerControlState s).indices 20=(if s.indices 21+1<s.indices 0 then s.indices 20 else s.indices 19+2) ∧
    (outerControlState s).indices 21=(if s.indices 21+1<s.indices 0 then s.indices 21+1 else s.indices 19+3) ∧
    (outerControlState s).pc=(if s.indices 21+1<s.indices 0 then 6 else
      if s.indices 19+3<s.indices 0 then 6 else outerHaltPc) := by
  by_cases hq : s.indices 21+1<s.indices 0 <;> simp [outerControlState,hq,Function.update_apply]

theorem outer_control_ticks_bound (s : MachineState) : outerControlTicks s ≤ 6 := by
  unfold outerControlTicks
  split <;> omega

end NLARootSeedHessenbergPair
end
