module

public import SpectralRegularisation.Implementation.RootTerminalRadiusFrameWork
public import SpectralRegularisation.Implementation.RootNaturalRegisterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalExecution
open DeterministicSpectralRegularisation NLARootNaturalRegisterCompiler
set_option maxRecDepth 64000 in
set_option maxHeartbeats 12000000 in
theorem preserves_level : 91010∉naturalWrites sourceDirections := by decide +kernel
theorem level_word {t : ℕ} {s f : MachineState} (he : execute sourceDirections t s=some f) :
    f.indices 91010=s.indices 91010 := execute_index_frame sourceDirections t s f 91010 preserves_level he
end NLARootTerminalExecution
end
