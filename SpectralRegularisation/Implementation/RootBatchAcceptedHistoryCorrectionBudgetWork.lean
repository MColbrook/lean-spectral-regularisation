module

public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryRadiusWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference NLARootBatch.PricedIteration
open scoped Matrix.Norms.L2Operator
theorem accepted_correction_budget {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(acc:accelerated p)(used:k≤paperK p.n)
    (start current:CMatrix p.n)(initial:frob (start-physicalB p.n s)≤eta p)
    (motion:‖current-start‖≤2*(k:ℝ)*p.radius):‖current-A‖+eta p<p.delta/3:=by
  let x:Point p.n:=⟨physicalB p.n s,physicalE p.n s⟩
  have ledger:TerminalLedger p base j x:=cp.stored.ledger
  have e:= (terminal_ledger_window cp.stored.seed ledger).1
  have oldcount:(j:ℝ)≤(T p:ℝ):=by exact_mod_cast (terminal_ledger_length cp.stored.seed ledger).le
  have prior:=ledger.proxy.trans (mul_le_mul_of_nonneg_right oldcount (eta_positive p).le)
  rw [T_eta p] at prior
  have eqn:x.B-A=(base-A)+(x.B-base-x.E)+x.E:=by abel
  have dist:‖x.B-A‖≤‖base-A‖+proxyError base x+frob x.E:=by
    rw [eqn]
    calc _ ≤ ‖(base-A)+(x.B-base-x.E)‖+‖x.E‖:=norm_add_le _ _
         _ ≤ (‖base-A‖+‖x.B-base-x.E‖)+‖x.E‖:=add_le_add (norm_add_le _ _) le_rfl
         _ ≤ _:=add_le_add (add_le_add le_rfl (operator_le_frob _)) (operator_le_frob _)
  have decomp:current-A=(current-start)+(start-x.B)+(x.B-A):=by abel
  have travel:‖current-A‖≤‖current-start‖+‖start-x.B‖+‖x.B-A‖:=by
    rw [decomp];exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have first:‖start-x.B‖≤eta p:=(operator_le_frob _).trans initial
  have rho:=total_pending_radius p acc used
  have etaB:=NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta (show 1≤p.n by have:=p.order;omega) p.level_positive p.delta_positive.le
  change eta p≤p.delta/(2:ℝ)^30 at etaB
  nlinarith only [prior,e,dist,cp.stored.seed.perturbation,travel,first,motion,rho,etaB,p.delta_positive]
end NLARootBatch.Log.Pack
end
