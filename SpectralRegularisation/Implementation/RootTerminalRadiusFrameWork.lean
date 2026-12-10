module

public import SpectralRegularisation.Implementation.RootTerminalSourceDirectionsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalExecution
open DeterministicSpectralRegularisation NLARealRegisterFrames
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem preserves_radius : programKeepsReal sourceDirections 106180 := by
  unfold programKeepsReal
  decide +kernel

theorem radius_word {t : ℕ} {s f : MachineState} (he : execute sourceDirections t s=some f) :
    f.registers 106180=s.registers 106180 := execute_keeps_real sourceDirections 106180 t s f preserves_radius he
end NLARootTerminalExecution
end
