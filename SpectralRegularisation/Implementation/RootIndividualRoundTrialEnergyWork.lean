module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirectionsExecution
open scoped Matrix.Norms.L2Operator BigOperators

theorem round_trial_energy_bound {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b r f : MachineState}
    (h : RoundObservation p A base j b r f) (F : CMatrix p.n) (y : ℂ) :
    let x : Point p.n := ⟨physicalB p.n b,physicalE p.n b⟩
    let trial := phasePoint p x F F y
    trial.B.charpoly.discr ≠ 0 → ‖trial.B‖ ≤ 2 → potential p x ≤ potential p trial →
      frob trial.E < p.delta/(2:ℝ)^10 ∧ ‖trial.B-A‖ < p.delta/3 ∧ ‖trial.B‖ < 2 ∧
      G0 p < ‖trial.B.charpoly.discr‖ ∧ trial.B.charpoly.Separable := by
  intro x trial nz cap gain
  have same : proxyError base trial = proxyError base x := by
    unfold proxyError
    change frob (x.B+((p.radius:ℂ)*y) • F-base-(x.E+((p.radius:ℂ)*y) • F)) = frob (x.B-base-x.E)
    congr 1; abel
  have count : (j:ℝ) ≤ (T p:ℝ) := by exact_mod_cast (terminal_ledger_length h.seed h.ledger).le
  have err := h.ledger.proxy.trans (mul_le_mul_of_nonneg_right count (eta_positive p).le)
  have floor : Real.log ‖base.charpoly.discr‖ ≤ potential p x := by
    have known : Real.log ‖base.charpoly.discr‖+(j:ℝ)≤potential p x := h.ledger.gain
    linarith only [known,Nat.cast_nonneg j (α:=ℝ)]
  exact bootstrap_from_derived_floor p A base trial h.seed.input_bound h.seed.perturbation h.seed.discriminant
    nz cap (same ▸ err) (by linarith only [floor,gain])

end NLARootIndividualReference
end
