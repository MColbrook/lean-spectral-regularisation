module

public import SpectralRegularisation.Implementation.RootTerminalLoopPhaseBudgetWork
public import SpectralRegularisation.Implementation.RootTerminalLoopTrialLedgerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_machine_amplitude {p : Parameters} {A base trial proxy : CMatrix p.n} {j : ℕ} {b scan f : MachineState}
    {z c : ℂ} {i : Fin p.n} {amp : ℕ}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices) (frame : Frame b scan)
    (d : Directions p.n scan f i)
    (ph : PhaseChoice p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) amp c z)
    (ab : (amp:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (coefficient p (physicalE p.n b) (F p.n f))) :
    (amp:ℝ)≤2+2^28*(p.n:ℝ)^4*(p.L:ℝ) := by
  let g:=loop_basis seed h m spans frame
  have size:=recurrent_direction_step_norm p g d _ ph
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive] at size
  have grow : p.radius*‖F p.n f‖≤(p.radius*‖z‖)*‖F p.n f‖:=by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ph.radius.1 p.radius_positive.le
  have h2:‖F p.n f‖≤2:=by
    apply (le_of_mul_le_mul_left _ p.radius_positive)
    simpa only [mul_comm (2:ℝ) p.radius] using grow.trans size
  exact loop_phase_budget seed h (F p.n f) h2 ab
#print axioms loop_machine_amplitude
end NLARootTerminalContinuation
end
