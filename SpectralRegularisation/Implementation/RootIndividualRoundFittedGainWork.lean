module

public import SpectralRegularisation.Implementation.RootIndividualRoundWeightsWork
public import SpectralRegularisation.Implementation.RootRepeatedFittedCertificateWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialIndividualGainWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalPencilWork

@[expose] public section

noncomputable section
set_option autoImplicit false
/-! The projection identities and fitted-vector argument are adapted from RootRepeatedIndividualGainWork. The state now comes from an arbitrary accepted correction. -/
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator BigOperators

def roundPencil {p : Parameters} {A base : CMatrix p.n} {b r f : MachineState} {round : ℕ}
    (h : RoundObservation p A base round b r f) (g : MachineState) : SimpleMatrixPencil p.n where
  B:=physicalB p.n b
  X:=physicalX p.n b
  W:=physicalW p.n b
  eigenvals:=physicalValues p.n b
  hXW:=h.right_inverse
  hWX:=h.left_inverse
  hB:=h.diagonalization
  hSimple:=h.injective
  u:=readVector p.n g.memory (g.indices 110014)
  v:=fun i=>star (readVector p.n g.memory (g.indices 110015) i)

/-- Both gain conclusions use the accumulated proxy at the second individual
step. The phase and correction certificates have separate machine proofs. -/
theorem round_fitted_gain {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState} {round : ℕ} {k : ℕ}
    (h : RoundObservation p A base round b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (weights : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let D:=roundPencil h g
    let x : Point p.n:=⟨D.B,physicalE p.n b⟩
    let F:=outerProduct D.u D.v
    ∀ (degree : ℕ) (c y : ℂ) (C : CMatrix p.n),PhaseChoice p x F F degree c y → frob C≤eta p →
      (9/10:ℝ)*‖(phasePoint p x F F y).B.charpoly.discr‖≤‖(corrected (phasePoint p x F F y) C).B.charpoly.discr‖ →
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤potential p (phasePoint p x F F y) ∧
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤potential p (corrected (phasePoint p x F F y) C) := by
  intro D x F degree c y C phase corr retention
  have mass := (observed_individual_mass h flag).2
  have window := round_weight_window h
  have nd:=(frame.ports 0 (by decide)).trans h.dimension
  have fit:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res weights
  let gamma:=fun i : Fin p.n=>NLAIndividualReferenceSelector.weight r i.val
  let u0:=readVector p.n g.memory (g.indices 110010)
  let v0:=readVector p.n g.memory (g.indices 110011)
  have cert : NLAIndividualAllocatedDirectionsMath.Certificate p.n D.X D.W (fun i=>(gamma i:ℝ))
      u0 v0 D.u (fun i=>star (D.v i)) k:=by simpa only [D,roundPencil,gamma,u0,v0,star_star] using fit
  exact individual_gain p acc D (physicalE p.n b) gamma u0 v0 k degree c y C cert mass window phase corr retention
end NLARootIndividualReference
end
