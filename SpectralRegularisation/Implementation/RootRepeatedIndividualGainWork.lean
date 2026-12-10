module

public import SpectralRegularisation.Implementation.RootRepeatedFittedCertificateWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialIndividualGainWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalPencilWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator BigOperators

def fittedPencil {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (g : MachineState) : SimpleMatrixPencil p.n where
  B:=physicalB p.n b
  X:=physicalX p.n b
  W:=physicalW p.n b
  eigenvals:=physicalValues p.n b
  hXW:=h.installed.1.right_inverse
  hWX:=h.installed.1.left_inverse
  hB:=h.installed.1.diagonalization
  hSimple:=h.installed.1.injective
  u:=readVector p.n g.memory (g.indices 110014)
  v:=fun i=>star (readVector p.n g.memory (g.indices 110015) i)

/-- Both gain conclusions use the accumulated proxy at the second individual
step. The phase and correction certificates have separate machine proofs. -/
theorem fitted_gain {p : Parameters} {A : CMatrix p.n} {dir b r f g : MachineState} {z : ℂ} {k : ℕ}
    (h : SelectedAgain p A dir z b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (weights : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let D:=fittedPencil h g
    let x : Point p.n:=⟨D.B,physicalE p.n b⟩
    let F:=outerProduct D.u D.v
    ∀ (degree : ℕ) (c y : ℂ) (C : CMatrix p.n),PhaseChoice p x F F degree c y → frob C≤eta p →
      (9/10:ℝ)*‖(phasePoint p x F F y).B.charpoly.discr‖≤‖(corrected (phasePoint p x F F y) C).B.charpoly.discr‖ →
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤potential p (phasePoint p x F F y) ∧
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤potential p (corrected (phasePoint p x F F y) C) := by
  intro D x F degree c y C phase corr retention
  obtain ⟨_,mass,window⟩:=repeated_mass_and_window h flag
  have nd:=(frame.ports 0 (by decide)).trans h.installed.1.dimension
  have fit:=NLARootRecurrentDirection.fitted_certificate nd frame h.installed.2.1 res weights
  let gamma:=fun i : Fin p.n=>NLAIndividualReferenceSelector.weight r i.val
  let u0:=readVector p.n g.memory (g.indices 110010)
  let v0:=readVector p.n g.memory (g.indices 110011)
  have cert : NLAIndividualAllocatedDirectionsMath.Certificate p.n D.X D.W (fun i=>(gamma i:ℝ))
      u0 v0 D.u (fun i=>star (D.v i)) k:=by simpa only [D,fittedPencil,gamma,u0,v0,star_star] using fit
  exact individual_gain p acc D (physicalE p.n b) gamma u0 v0 k degree c y C cert mass window phase corr retention
end NLARootIndividualReference
end
