module

public import SpectralRegularisation.Implementation.RootIndividualRoundTrialGainWork
public import SpectralRegularisation.Implementation.RootSecondIndividualTrialGainWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
/-! The argument from RootSecondIndividualTrialGeometryWork applied to the arrays and fitted directions of an arbitrary observed round. -/
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLADegreeOneStationaryCount
  NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem round_trial_size_and_simple {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState}
    {round : ℕ} {y : ℂ} {k Ab : ℕ} (h : RoundObservation p A base round b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (normA : ‖A‖≤1) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    (phasePoint p x F F y).B.charpoly.discr≠0 ∧ ‖(phasePoint p x F F y).B-A‖<p.delta/2 ∧
      ‖(phasePoint p x F F y).B‖≤2 ∧ ‖((p.radius:ℂ)*y) • F‖≤2*p.radius :=by
  intro F x phase
  let D:=roundPencil h g
  have nd:=(frame.ports 0 (by decide)).trans h.dimension
  have cert:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res wt
  have outer : F=outerProduct D.u D.v:=round_adjusted_fitted h g
  have leu : ‖euclidean D.u‖≤1:=cert.norm_left
  have lev : ‖euclidean D.v‖≤1:=(euclidean_star_norm _).le.trans cert.norm_right
  have cap:=outer_frobenius_cap D.u D.v leu lev
  have phase' : PhaseChoice p ⟨D.B,x.E⟩ (outerProduct D.u D.v) F Ab (coefficient p x.E F) y:=by
    change PhaseChoice p x (outerProduct D.u D.v) F Ab (coefficient p x.E F) y
    rwa [←outer]
  have nom : frobeniusSquared F≤1:=outer ▸ cap
  have nz:=(phase_gain_from_mean p D x.E F Ab _ y phase' nom).1
  have val : (phasePoint p x F F y).B.charpoly.discr≠0:=by
    change (D.B+((p.radius:ℂ)*y) • F).charpoly.discr≠0
    rw [outer];exact nz
  have op : ‖F‖≤1:=by rw [outer];exact NLARootOldPoleDiscriminant.outer_norm_le_one D.u D.v leu lev
  have yr:=phase_radius_square p _ _ _ _ _ _ phase
  have yb : ‖y‖≤2:=by nlinarith only [yr,sq_nonneg (‖y‖-1)]
  have move : ‖((p.radius:ℂ)*y) • F‖≤2*p.radius :=by
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left yb p.radius_positive.le) op (norm_nonneg _) (mul_nonneg p.radius_positive.le (by norm_num : (0:ℝ)≤2))]
  have near : ‖(phasePoint p x F F y).B-A‖<p.delta/2:=by
    change ‖physicalB p.n b+((p.radius:ℂ)*y) • F-A‖<_
    rw [show physicalB p.n b+((p.radius:ℂ)*y) • F-A=(physicalB p.n b-A)+((p.radius:ℂ)*y) • F by abel]
    exact (norm_add_le _ _).trans_lt (by linarith only [(NLARootTerminalContinuation.terminal_ledger_window h.seed h.ledger).2.1,move,radius_small p,p.delta_positive])
  have nrm:=norm_add_le ((phasePoint p x F F y).B-A) A
  rw [sub_add_cancel] at nrm
  exact ⟨val,near,by linarith only [near,nrm,normA,p.delta_half],move⟩
end NLARootIndividualReference
end
