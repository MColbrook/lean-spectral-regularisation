module

public import SpectralRegularisation.Implementation.RootPairScalingPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation

theorem prefixState_fields (s : MachineState) :
    (prefixState s).registers 4=max (max |s.registers 0| |s.registers 1|)
      (max |s.registers 2| |s.registers 3|) ∧
    (prefixState s).registers 10=0 ∧
    (prefixState s).memory=s.memory ∧ (prefixState s).indices=s.indices ∧
    ∀ j,j < 4 ∨ 20 ≤ j → (prefixState s).registers j=s.registers j := by
  classical
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · simp [prefixState,absState,maxState,relocateState]
  · simp [prefixState,absState,maxState,relocateState]
  · intro j hj
    have h4 : j ≠ 4 := by omega
    have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    have h7 : j ≠ 7 := by omega
    have h8 : j ≠ 8 := by omega
    have h10 : j ≠ 10 := by omega
    have h11 : j ≠ 11 := by omega
    simp [prefixState,absState,maxState,relocateState,h4,h5,h6,h7,h8,h10,h11]

end NLARootPairScaling
end
