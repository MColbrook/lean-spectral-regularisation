module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseGeometryWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialBootstrapWork

@[expose] public section

/-! The accepted perturbation and its subsequently computed correction
remain within one half of the requested distance from the input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem corrected_trial_close (p : Parameters) (A B Δ : CMatrix p.n)
    (trial : ‖B-A‖<p.delta/3) (size : frob Δ≤eta p) :
    ‖B+Δ-A‖<p.delta/2 := by
  have op := (operator_le_frob Δ).trans size
  have small := NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta
    (by have := p.order; omega) p.level_positive p.delta_positive.le
  change eta p≤p.delta/(2:ℝ)^30 at small
  have bound : ‖B+Δ-A‖≤‖B-A‖+‖Δ‖ := by
    rw [show B+Δ-A=(B-A)+Δ by abel]
    exact norm_add_le _ _
  linarith only [bound,trial,op,small,p.delta_positive]

theorem corrected_trial_norm {p : Parameters} {A B Δ : CMatrix p.n}
    (normA : ‖A‖≤1) (close : ‖B+Δ-A‖<p.delta/2) : ‖B+Δ‖<2 := by
  have u : ‖B+Δ‖≤‖B+Δ-A‖+‖A‖:=by simpa using norm_add_le (B+Δ-A) A
  linarith only [u,normA,close,p.delta_half]

end NLARootIndividualReference
end
