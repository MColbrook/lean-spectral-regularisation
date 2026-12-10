module

public import SpectralRegularisation.Implementation.RootFirstIndividualSourceGainWork

@[expose] public section

/-! Reuse the same gain theorem and circle certificate with the
actually computed subsequent low-rank correction. Both the Frobenius
budget and the discriminant retention are required of that correction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualGain
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLADegreeOneStationaryCount NLAIndividualReferenceSelector NLAIndividualMatrixVector
open scoped Matrix.Norms.L2Operator BigOperators

theorem retained_corrected_phase_gain {backend : NLAExternalUniformMatrixBackend.UniformBackend}
    {n ticks arena Ab A j : ℕ} {A0 : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (C : CMatrix p.n) (corr : frob C≤eta p)
    (retention : let x:=NLARootFirstIndividualPhase.point p initial
                 let F:=NLARootFirstIndividualPencil.F p.n initial
                 (9/10:ℝ)*‖(phasePoint p x F F z).B.charpoly.discr‖≤‖((phasePoint p x F F z).B+C).charpoly.discr‖) :
    let x:=NLARootFirstIndividualPhase.point p initial
    let F:=NLARootFirstIndividualPencil.F p.n initial
    potential p x+(∑ i : Fin n,(weight directions i:ℝ))/100 ≤ potential p (corrected (phasePoint p x F F z) C) := by
  have hn:=h.prior.parameters.1
  subst n
  let sel:=h.prior.prior.direction
  let D:=dirPencil sel.reference
  let u0:=readVector p.n directions.memory (directions.indices 110010)
  let v0:=readVector p.n directions.memory (directions.indices 110011)
  let gamma:=fun i:Fin p.n=>weight directions i
  obtain ⟨large,_,mass,k,cert,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ sel h.prior.prior.called
  have act : accelerated p := ⟨by rw [sel.first_selection.parameter_depth];decide,large⟩
  have mass' : p.n≤∑ i,gamma i := mass.trans_eq (sum_weights directions _ sel.reference.dimension)
  have dirs:=phase_directions h
  have paperF : NLARootFirstIndividualPencil.F p.n initial=outerProduct D.u D.v :=
    dirs.2.trans (NLARootFirstIndividualUpdate.adjusted_outer _ _)
  have paperX : NLARootFirstIndividualPhase.point p initial=⟨D.B,0⟩ := by
    exact congrArg (fun b=>(⟨b,0⟩:Point p.n)) dirs.1
  have phase:=NLARootFirstIndividualUpdate.adjusted_phase h
  rw [paperF,paperX] at phase
  have cert' : NLAIndividualAllocatedDirectionsMath.Certificate p.n D.X D.W
      (fun i=>(gamma i:ℝ)) u0 v0 D.u (fun i=>star (D.v i)) k := by
    simpa only [D,dirPencil,gamma,u0,v0,star_star] using cert
  dsimp only at retention
  rw [paperX,paperF] at retention
  have gain:=individual_gain p act D 0 gamma u0 v0 k Ab 0 z C cert' mass'
    (fun i hi=>direction_window sel i hi) phase corr retention
  dsimp only
  rw [paperX,paperF]
  exact gain.2

end NLARootFirstIndividualGain
end
