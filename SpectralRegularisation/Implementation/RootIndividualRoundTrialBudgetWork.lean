module

public import SpectralRegularisation.Implementation.RootIndividualRoundTrialEnergyWork
public import SpectralRegularisation.Implementation.RootIndividualRoundTrialGeometryWork
public import SpectralRegularisation.Implementation.RootIndividualRoundLedgerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirectionsExecution
open scoped Matrix.Norms.L2Operator BigOperators

theorem round_corrected_ledger {p : Parameters} {A base : CMatrix p.n} {j k Ab : ℕ}
    {b r f g last : MachineState} {y : ℂ} (h : RoundObservation p A base j b r f)
    (flag : f.indices 114016=1) (acc : accelerated p)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),
      inputWeights (NLARootRecurrentDirection.input f) i = (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let F := NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n := ⟨physicalB p.n b,physicalE p.n b⟩
    let trial := phasePoint p x F F y
    PhaseChoice p x F F Ab (coefficient p x.E F) y → Materialized p trial.B trial.E last →
    potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100 ≤
      potential p ⟨physicalB p.n last,physicalE p.n last⟩ →
    TerminalLedger p base (j+1) ⟨physicalB p.n last,physicalE p.n last⟩ ∧ j+1<T p ∧
      frob (physicalE p.n last)<p.delta/(2:ℝ)^10 ∧ ‖physicalB p.n last-A‖<p.delta/3 ∧
      ‖physicalB p.n last‖<2 ∧ G0 p<‖(physicalB p.n last).charpoly.discr‖ ∧
      (physicalB p.n last).charpoly.Separable := by
  intro F x trial phase m gain
  have cap := round_trial_size_and_simple h h.frame res wt h.seed.input_bound phase
  exact individual_round_ledger h acc flag (((p.radius:ℂ)*y) • F) cap.2.2.2 m gain

end NLARootIndividualReference
end
