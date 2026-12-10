module

public import SpectralRegularisation.Implementation.RootBatchActualStarterHeadRadiusWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchCorrectedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
  NLARootBatch.PricedIteration
open scoped Matrix.Norms.L2Operator
theorem accepted_head_window {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(acc:accelerated p)(used:k≤paperK p.n)
    (start M:CMatrix p.n)(initial:frob (start-physicalB p.n s)≤eta p)
    (motion:‖M-start‖≤2*(k:ℝ)*p.radius):‖M‖≤3/2 ∧ k+1≤p.n ∧ k≤T p:=by
  have window:‖physicalB p.n s-A‖ < p.delta/3:=(terminal_ledger_window cp.stored.seed cp.stored.ledger).2.1
  have eps:=NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta (show 1≤p.n by have:=p.order;omega)
    p.level_positive p.delta_positive.le
  change eta p≤p.delta/(2:ℝ)^30 at eps
  have r:=total_pending_radius p acc used
  have first:‖start‖-‖physicalB p.n s‖≤eta p:=(norm_sub_norm_le _ _).trans ((operator_le_frob _).trans initial)
  have m:=norm_sub_norm_le M start
  have prior:=norm_sub_norm_le (physicalB p.n s) A
  have small:=paperK_square_bound p.n acc.2
  have k2: k^2≤p.n:=(Nat.pow_le_pow_left used 2).trans small
  have Kbig:=acc.2
  have ct:=batch_change_count cp.stored.seed cp.stored.ledger used
  refine ⟨?_,?_,by omega⟩
  · nlinarith only [eps,r,window,first,m,motion,prior,cp.stored.seed.input_bound,p.delta_half,p.delta_positive]
  · by_cases k2small:k≤1
    · have:=p.order;omega
    · have one:1≤k-1:=by omega
      have product:2*k≤k*k:=Nat.mul_le_mul_right k (by omega)
      rw [pow_two] at k2;omega
end NLARootBatch.Log.Pack
end
