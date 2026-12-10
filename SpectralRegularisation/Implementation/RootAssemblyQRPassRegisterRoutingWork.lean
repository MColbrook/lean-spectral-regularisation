module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

/-- Current packed-pass ABI: 178103 is b, 178152 the actual second residual,
and 178100 the ambient dimension. No arithmetic or indirect reads are hidden. -/
def routePackedPass:Program:=[
  .indexLiteral 94 0 1,.indexAdd 104 178103 94 2,.indexAdd 105 178152 94 3,.indexAdd 106 178100 94 4,.halt]

def routedPass (s:MachineState):MachineState:=
  {s with
    pc := 4
    indices :=Function.update (Function.update (Function.update (Function.update s.indices 94 0)
      104 (s.indices 178103)) 105 (s.indices 178152)) 106 (s.indices 178100)}

theorem route_completed_pass (s:MachineState) (pc:s.pc=0):
    execute routePackedPass 4 s=some (routedPass s) ∧ Halted routePackedPass (routedPass s) ∧
    (routedPass s).indices 104=s.indices 178103 ∧ (routedPass s).indices 105=s.indices 178152 ∧
    (routedPass s).indices 106=s.indices 178100 ∧ (routedPass s).memory=s.memory ∧
    (routedPass s).registers=s.registers ∧
    (∀ (i : ℕ), i≠94 → i≠104 → i≠105 → i≠106 → (routedPass s).indices i=s.indices i):=by
  refine ⟨by simp [routePackedPass,routedPass,execute,step,pc],rfl,by simp [routedPass],
    by simp [routedPass],by simp [routedPass],rfl,rfl,?_⟩
  intro i a b c d
  simp [routedPass,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,Function.update_of_ne d]
end NLARootMixedQR
end
