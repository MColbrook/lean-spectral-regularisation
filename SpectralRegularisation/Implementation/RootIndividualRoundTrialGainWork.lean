module

public import SpectralRegularisation.Implementation.RootIndividualRoundFittedGainWork
public import SpectralRegularisation.Implementation.RootSecondIndividualExecutedPhaseWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSpectraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
/-! The argument from RootSecondIndividualTrialGainWork applied to the arrays and fitted directions of an arbitrary observed round. -/
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator BigOperators

theorem round_adjusted_fitted {p : Parameters} {A base : CMatrix p.n} {b r f : MachineState} {round : ℕ}
    (h : RoundObservation p A base round b r f) (g : MachineState) :
    NLARootRecurrentPenalty.adjusted p.n g=outerProduct (roundPencil h g).u (roundPencil h g).v :=by
  exact NLARootFirstIndividualUpdate.adjusted_outer
    (readVector p.n g.memory (g.indices 110014)) (readVector p.n g.memory (g.indices 110015))

theorem round_trial_gain_avoid {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState} {round : ℕ} {k Ab : ℕ}
    (h : RoundObservation p A base round b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (weights : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (y : ℂ) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤potential p (phasePoint p x F F y) ∧
    ∀ i : Fin p.n,¬(phasePoint p x F F y).B.charpoly.IsRoot (physicalValues p.n b i) :=by
  intro F x phase
  let ref := h
  let D:=roundPencil h g
  have outer : F=outerProduct D.u D.v:=round_adjusted_fitted h g
  have zf : frob (0:CMatrix p.n)≤eta p:=by simpa [frob,frobeniusSquared] using (eta_positive p).le
  have retention : (9/10:ℝ)*‖(phasePoint p x F F y).B.charpoly.discr‖≤
      ‖(corrected (phasePoint p x F F y) 0).B.charpoly.discr‖:=by
    simp only [corrected,add_zero]
    linarith only [norm_nonneg (phasePoint p x F F y).B.charpoly.discr]
  have zphase:=phase
  rw [outer] at zphase retention
  have gain:=round_fitted_gain h flag acc frame res weights Ab (coefficient p x.E F) y 0 (by
    change PhaseChoice p x (outerProduct D.u D.v) (outerProduct D.u D.v) Ab (coefficient p x.E F) y
    rw [outer];exact zphase) zf retention
  refine ⟨?_,?_⟩
  · rw [outer];exact gain.1
  · have nz : y≠0:=by intro eq;have rr:=phase.radius.1;rw [eq,norm_zero] at rr;norm_num at rr
    have rr : (p.radius:ℂ)≠0:=by exact_mod_cast (ne_of_gt p.radius_positive)
    have nd:=(frame.ports 0 (by decide)).trans ref.dimension
    have fit:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res weights
    intro i
    exact NLARootFirstIndividualUpdate.avoids_old_values
      (physicalB p.n b) (physicalX p.n b) (physicalW p.n b) (physicalValues p.n b)
      (readVector p.n g.memory (g.indices 110014)) (readVector p.n g.memory (g.indices 110015))
      ref.left_inverse ref.right_inverse ref.diagonalization ref.injective (fun i=>(fit.reference_nonzero i).1)
      (fun i=>(fit.reference_nonzero i).2) _ (mul_ne_zero rr nz) i
end NLARootIndividualReference
end
