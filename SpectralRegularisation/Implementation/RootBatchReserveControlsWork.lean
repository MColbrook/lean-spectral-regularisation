module

public import SpectralRegularisation.Implementation.RootAssemblySavedStarterFrameWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryReservedLogFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootBatch.Log.Pack NLARootIndividualReference NLARealRegisterFrames
theorem seed_reserve_round_controls {p:NLARootLocalStagePotential.Parameters}{a f:MachineState}{t:ℕ}
    (ctrl:RoundControls p a)(go:execute seedAndRoom t a=some f):RoundControls p f:=by
  constructor
  · exact (execute_keeps_index seedAndRoom 91010 _ _ _ (by unfold programKeepsIndex;decide +kernel) go).trans ctrl.level
  · exact (execute_keeps_real seedAndRoom 106180 _ _ _ (by unfold programKeepsReal;decide +kernel) go).trans ctrl.radius
  · exact (execute_keeps_real seedAndRoom 90000 _ _ _ (by unfold programKeepsReal;decide +kernel) go).trans ctrl.delta
  · exact (execute_keeps_real seedAndRoom 114000 _ _ _ (by unfold programKeepsReal;decide +kernel) go).trans ctrl.scanRadius
  · exact (execute_keeps_real seedAndRoom 114001 _ _ _ (by unfold programKeepsReal;decide +kernel) go).trans ctrl.threshold
  · exact (execute_keeps_index seedAndRoom 114004 _ _ _ (by unfold programKeepsIndex;decide +kernel) go).trans ctrl.allowance
end NLARootBatch.ReferenceStarter
end
