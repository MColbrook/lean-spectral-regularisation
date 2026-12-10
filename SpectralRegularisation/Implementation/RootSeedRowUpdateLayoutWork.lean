module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation

theorem Layout.difference_inputs {s : MachineState} (h : Layout s) :
    s.indices 26+2*s.indices 0 ≤ differenceBase s ∧
      s.indices 91050+2*s.indices 0 ≤ differenceBase s := by
  have hp := h.polynomial_end
  unfold differenceBase
  constructor <;> omega

theorem reverse_separation (s : MachineState) :
    differenceBase s+2*s.indices 0 ≤ descendingBase s := le_rfl

theorem Layout.transpose_separation {s : MachineState} (h : Layout s) :
    s.indices 30+2*s.indices 0*(s.indices 0+1) ≤ transposeBase s := by
  have hi := h.inverse_end
  unfold transposeBase descendingBase differenceBase
  nlinarith

theorem product_separations (s : MachineState) :
    transposeBase s+2*s.indices 0*s.indices 0 ≤ rowBase s ∧
      descendingBase s+2*s.indices 0 ≤ rowBase s := by
  unfold rowBase transposeBase
  constructor <;> nlinarith

theorem Layout.copy_separation {s : MachineState} (h : Layout s) :
    s.indices 16+2*(s.indices 0*s.indices 0) ≤ updatedBase s := by
  have hh := h.h_end
  unfold updatedBase rowBase transposeBase descendingBase differenceBase
  omega

theorem Layout.update_separations {s : MachineState} (h : Layout s) :
    s.indices 16+2*s.indices 0 ≤ updatedBase s ∧
      rowBase s+2*s.indices 0 ≤ updatedBase s := by
  have hn := h.dimension
  have hh := h.copy_separation
  have hn2 := Nat.mul_le_mul_left (s.indices 0) hn
  constructor
  · nlinarith
  · exact le_rfl

theorem output_row_end (s : MachineState) (hn : 2 ≤ s.indices 0) :
    updatedBase s+2*s.indices 0 ≤ workspaceEnd s := by
  have hn2 := Nat.mul_le_mul_left (s.indices 0) hn
  unfold workspaceEnd
  nlinarith

theorem Layout.sources_before_difference {s : MachineState} (h : Layout s) :
    s.indices 16+2*(s.indices 0*s.indices 0) ≤ differenceBase s ∧
      s.indices 30+2*(s.indices 0*s.indices 0) ≤ differenceBase s ∧
      s.indices 26+2*(s.indices 0+1) ≤ differenceBase s ∧
      s.indices 91050+2*(s.indices 0+1) ≤ differenceBase s := by
  have hh := h.h_end
  have hi := h.inverse_end
  have hp := h.polynomial_end
  unfold differenceBase
  omega

theorem intermediate_order (s : MachineState) :
    differenceBase s ≤ descendingBase s ∧ descendingBase s ≤ transposeBase s ∧
      transposeBase s ≤ rowBase s ∧ rowBase s ≤ updatedBase s ∧ updatedBase s ≤ workspaceEnd s := by
  unfold workspaceEnd updatedBase rowBase transposeBase descendingBase
  omega

end NLARootSeedRowUpdateMachine
end
