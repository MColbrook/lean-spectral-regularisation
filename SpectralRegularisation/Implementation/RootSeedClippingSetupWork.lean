module

public import SpectralRegularisation.Implementation.RootSeedClippingProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation

def setupState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 5 0
  let r:=Function.update r 4 ((s.registers 88)^2)
  let i:=Function.update s.indices 48800 1
  let i:=Function.update i 48801 2
  let i:=Function.update i 48802 0
  let i:=Function.update i 48803 (2*s.indices 0+2)
  let i:=Function.update i 48804 (s.indices 15+2*s.indices 0)
  {s with pc:=9,registers:=r,indices:=i}

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute clipProgram 9 s=some (setupState s) := by
  simp [execute,step,clipProgram,setupState,hpc,pow_two]

theorem setup_values (s : MachineState) :
    (setupState s).registers 4=(s.registers 88)^2 ∧
    (setupState s).registers 5=0 ∧
    (setupState s).indices 48800=1 ∧
    (setupState s).indices 48801=2 ∧
    (setupState s).indices 48802=0 ∧
    (setupState s).indices 48803=2*s.indices 0+2 ∧
    (setupState s).indices 48804=s.indices 15+2*s.indices 0 := by
  simp [setupState]

theorem setup_frame (s : MachineState) :
    (setupState s).memory=s.memory ∧
    (∀r, 6 ≤ r → (setupState s).registers r=s.registers r) ∧
    (∀i, (i < 48800 ∨ 48807 ≤ i) → (setupState s).indices i=s.indices i) := by
  refine ⟨rfl,?_,?_⟩
  · intro r hr
    simp [setupState,Function.update_apply,show r ≠ 4 by omega,show r ≠ 5 by omega]
  · intro i hi
    simp [setupState,Function.update_apply,show i ≠ 48800 by omega,show i ≠ 48801 by omega,
      show i ≠ 48802 by omega,show i ≠ 48803 by omega,show i ≠ 48804 by omega]

end NLARootSeedClippingMachine
end
