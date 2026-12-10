module

public import SpectralRegularisation.Implementation.RootBatchInitialRecurrentReferenceBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchCorrectedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
open scoped Matrix.Norms.L2Operator
theorem starter_has_head_radius {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(M:CMatrix p.n)(step:frob (M-physicalB p.n s)≤eta p):‖M‖≤3/2:=by
  have window:‖physicalB p.n s-A‖ < p.delta/3:=(terminal_ledger_window cp.stored.seed cp.stored.ledger).2.1
  have small:=NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta (show 1≤p.n by have:=p.order;omega)
    p.level_positive p.delta_positive.le
  change eta p≤p.delta/(2:ℝ)^30 at small
  have moved:‖M‖-‖physicalB p.n s‖≤eta p:=(norm_sub_norm_le _ _).trans ((operator_le_frob _).trans step)
  have prior:=norm_sub_norm_le (physicalB p.n s) A
  nlinarith only [window,small,moved,prior,cp.stored.seed.input_bound,p.delta_half,p.delta_positive]
end NLARootBatch.Log.Pack
end
