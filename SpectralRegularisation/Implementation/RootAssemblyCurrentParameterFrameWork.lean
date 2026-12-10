module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace NLARootIndividualReference
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
/-- The selector's writes leave the physical tolerance and integer level
needed for the recursive packet and the adaptive shift untouched. -/
theorem rescan_parameter_words {p:Parameters} {b f:MachineState} {v:ℕ} (live:RoundControls p b)
    (ex:execute secondSelector v {b with pc:=0}=some f):
    f.registers 90000=p.delta ∧ f.indices 91010=p.L:=by
  constructor
  · have high:NLARealRegisterFrames.programRealWritesBelow secondSelector 89999:=by
      unfold NLARealRegisterFrames.programRealWritesBelow;decide
    exact (NLARealRegisterFrames.execute_keeps_large_reals secondSelector 89999 _ _ _ high ex 90000 (by decide)).trans live.delta
  · have safe:programKeepsIndex secondSelector 91010:=by unfold programKeepsIndex;decide
    exact (execute_keeps_index secondSelector 91010 _ _ _ safe ex).trans live.level
end NLARootIndividualReference
end
