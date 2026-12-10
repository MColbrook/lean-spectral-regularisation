module

public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryLedgerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.ReferenceStarter
theorem initial_ledger_from_discriminant {p:Parameters}(B E:CMatrix p.n)(μ:Fin p.n→ℂ)(disc:8*G0 p≤‖B.charpoly.discr‖)
    (bill:∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖B.charpoly.eval (μ i)‖):AcceptedLedger p ⟨B,E⟩ ⟨B,E⟩ 0 μ:=by
  have δ:=p.delta_positive
  have n0:0<(p.n:ℝ):=by exact_mod_cast (show 0<p.n by have:=p.order;omega)
  have pos:0<G0 p:=by unfold G0;positivity
  have nz:B.charpoly.discr≠0:=by intro h;rw [h,norm_zero] at disc;linarith
  exact AcceptedLedger.initial (p:=p) ⟨B,E⟩ μ nz bill
end NLARootBatch.Log.Pack
end
