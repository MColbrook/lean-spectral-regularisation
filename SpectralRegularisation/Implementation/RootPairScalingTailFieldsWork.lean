module

public import SpectralRegularisation.Implementation.RootPairScalingTailWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation

theorem tailZeroState_fields (s : MachineState) :
    (tailZeroState s).registers 4=s.registers 4 ∧
    (tailZeroState s).registers 5=0 ∧ (tailZeroState s).registers 6=0 ∧
    (tailZeroState s).registers 7=0 ∧ (tailZeroState s).registers 8=0 ∧
    (tailZeroState s).registers 9=0 ∧ (tailZeroState s).registers 16=0 := by
  simp [tailZeroState]

theorem tailPositiveState_fields (s : MachineState) :
    (tailPositiveState s).registers 4=s.registers 4 ∧
    (tailPositiveState s).registers 5=s.registers 0/s.registers 4 ∧
    (tailPositiveState s).registers 6=s.registers 1/s.registers 4 ∧
    (tailPositiveState s).registers 7=s.registers 2/s.registers 4 ∧
    (tailPositiveState s).registers 8=s.registers 3/s.registers 4 ∧
    (tailPositiveState s).registers 9=
      (((s.registers 0/s.registers 4)^2+(s.registers 1/s.registers 4)^2)+
       ((s.registers 2/s.registers 4)^2+(s.registers 3/s.registers 4)^2)) ∧
    (tailPositiveState s).registers 16=1 := by
  simp [tailPositiveState,pow_two]

theorem tail_states_frames (s : MachineState) :
    (tailZeroState s).memory=s.memory ∧ (tailZeroState s).indices=s.indices ∧
    (tailPositiveState s).memory=s.memory ∧ (tailPositiveState s).indices=s.indices ∧
    ∀ j,j < 4 ∨ 20 ≤ j →
      (tailZeroState s).registers j=s.registers j ∧
      (tailPositiveState s).registers j=s.registers j := by
  classical
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  have h5 : j ≠ 5 := by omega
  have h6 : j ≠ 6 := by omega
  have h7 : j ≠ 7 := by omega
  have h8 : j ≠ 8 := by omega
  have h9 : j ≠ 9 := by omega
  have h10 : j ≠ 10 := by omega
  have h11 : j ≠ 11 := by omega
  have h12 : j ≠ 12 := by omega
  have h13 : j ≠ 13 := by omega
  have h14 : j ≠ 14 := by omega
  have h15 : j ≠ 15 := by omega
  have h16 : j ≠ 16 := by omega
  simp [tailZeroState,tailPositiveState,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

end NLARootPairScaling
end
