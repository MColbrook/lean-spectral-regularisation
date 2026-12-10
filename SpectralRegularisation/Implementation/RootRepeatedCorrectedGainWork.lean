module

public import SpectralRegularisation.Implementation.RootSecondIndividualTrialGainWork
public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem repeated_corrected_gain {p : Parameters} {A : CMatrix p.n} {dir b r f g last : MachineState}
    {z y : ℂ} {k Ab : ℕ} (h : SelectedAgain p A dir z b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let trial:=phasePoint p x F F y
    PhaseChoice p x F F Ab (coefficient p x.E F) y → Materialized p trial.B trial.E last →
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤
        potential p ⟨physicalB p.n last,physicalE p.n last⟩ :=by
  intro F x trial phase m
  let C:=physicalB p.n last-trial.B
  have eq : trial.B+C=physicalB p.n last:=by dsimp only [C];abel
  have atOut : corrected trial C=⟨physicalB p.n last,physicalE p.n last⟩:=by
    change (⟨trial.B+C,trial.E⟩ : Point p.n)=⟨physicalB p.n last,physicalE p.n last⟩
    rw [eq,m.error]
  have keep : (9/10:ℝ)*‖trial.B.charpoly.discr‖≤‖(corrected trial C).B.charpoly.discr‖:=by
    rw [atOut];exact m.retention
  have size : frob C≤eta p:=m.small
  have outer : F=outerProduct (fittedPencil h g).u (fittedPencil h g).v:=adjusted_fitted h g
  have keep' := keep
  change _≤‖(corrected (phasePoint p x F F y) C).B.charpoly.discr‖ at keep'
  change (9/10:ℝ)*‖(phasePoint p x F F y).B.charpoly.discr‖≤_ at keep'
  rw [outer] at phase keep'
  have gain:=(fitted_gain h flag acc frame res wt Ab _ y C phase size keep').2
  rw [←outer] at gain
  change _≤potential p (corrected trial C) at gain
  rwa [atOut] at gain
end NLARootIndividualReference
end
