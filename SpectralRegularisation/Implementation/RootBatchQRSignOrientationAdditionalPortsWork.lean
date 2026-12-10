module

public import SpectralRegularisation.Implementation.RootBatchQRSignStartCoordinatesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryControlFramesWork
public import SpectralRegularisation.Implementation.RootBatchSelectedScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames NLALocalIterationMixedMomentLoopCode
def signQueryFollows (side : Bool):=code 181220 180012 181239 (signQueryDirectoryGroup side)
def signUseOrientation (side : Bool):=sequenceProgram (signStartQuery side) (signQueryFollows side)
theorem single_orientation_extra_frame (side : Bool) {a f : MachineState} {t : ℕ} (go : execute (signUseOrientation side) t a=some f) :
    ∀ k,k∈[130803,130804,130805,130806,177002,177003,177004,178110,178111,178240,178241,179060,179061,179062,179063,183040,183041] →
    k≠queryCoordinatePort side → f.indices k=a.indices k:=by
  intro k hk ne
  apply execute_keeps_index _ _ _ _ _ _ go
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases side <;>
    first | contradiction | (unfold programKeepsIndex;decide +kernel)
end NLARootBatch.Packed
end
