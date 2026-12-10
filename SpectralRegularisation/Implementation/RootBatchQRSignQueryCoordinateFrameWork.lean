module

public import SpectralRegularisation.Implementation.RootBatchQRSignStartCoordinatesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupQueryStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARealRegisterFrames
theorem query_keeps_coordinate_port (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signQueryAll side) t a=some f):
    f.indices (queryCoordinatePort side)=a.indices (queryCoordinatePort side):=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
