module

public import SpectralRegularisation.Implementation.RootIndividualRoundLedgerStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator BigOperators

attribute [local irreducible] potential physicalB physicalE weight T frob G0

theorem individual_round_ledger {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b r f last : MachineState} (h : RoundObservation p A base k b r f)
    (acc : accelerated p) (flag : f.indices 114016=1) (U : CMatrix p.n)
    (step : ‖U‖ ≤ 2*p.radius)
    (m : Materialized p (physicalB p.n b+U) (physicalE p.n b+U) last)
    (gain : potential p ⟨physicalB p.n b,physicalE p.n b⟩ +
      (∑ i : Fin p.n, (weight r i : ℝ))/100 ≤ potential p ⟨physicalB p.n last,physicalE p.n last⟩) :
    TerminalLedger p base (k+1) ⟨physicalB p.n last,physicalE p.n last⟩ ∧ k+1<T p ∧
      frob (physicalE p.n last)<p.delta/(2:ℝ)^10 ∧ ‖physicalB p.n last-A‖<p.delta/3 ∧
      ‖physicalB p.n last‖<2 ∧ G0 p<‖(physicalB p.n last).charpoly.discr‖ ∧
      (physicalB p.n last).charpoly.Separable := by
  have large : 100≤p.n := (by decide : 100≤2^20).trans acc.2
  have unit := sum_gain_at_least_one
    (x:=potential p ⟨physicalB p.n b,physicalE p.n b⟩)
    (y:=potential p ⟨physicalB p.n last,physicalE p.n last⟩)
    (fun i : Fin p.n => weight r i.val) large
    (observed_individual_mass h flag).2 gain
  have recur := advance_stored_ledger (x:=⟨physicalB p.n b,physicalE p.n b⟩)
    (last:=last) h.seed h.ledger U step m unit
  have win := terminal_ledger_window h.seed recur
  exact ⟨recur,terminal_ledger_length h.seed recur,win.1,win.2.1,win.2.2.1,win.2.2.2.1,win.2.2.2.2⟩

end NLARootIndividualReference
end
