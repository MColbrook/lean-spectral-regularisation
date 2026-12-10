module

public import SpectralRegularisation.Implementation.RootAssemblyBatchRestartLedgerWork
public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootIndividualReference NLARootRecurrentSelector NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

/-- A full corrected batch can call the existing ordinary reference
selector on its genuine materialized memory. The correction, installed
normalization and the old input all refer to their original arrays. -/
theorem restart_from_materialized_batch {p : Parameters} (acc : accelerated p) {A base : CMatrix p.n}
    {j q : ℕ} {original finalState : MachineState} (old : StoredRound p A base j original)
    (started pending : Point p.n) (qcap : q≤paperK p.n)
    (starterProxy : started.E=physicalE p.n original)
    (starter : frob (started.B-physicalB p.n original)≤eta p)
    (inside : frob ((pending.B-started.B)-(pending.E-started.E))≤(q:ℝ)*eta p)
    (motion : ‖pending.B-started.B‖≤2*(q:ℝ)*p.radius)
    (pendingNZ : pending.B.charpoly.discr≠0)
    (starterDisc : (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖started.B.charpoly.discr‖)
    (gain : potential p started+(q:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p pending)
    (mat : Materialized p pending.B pending.E finalState) (spans : StoredSpans p.n finalState.indices)
    (normalized : InstalledNorms p finalState) (controls : RoundControls p finalState) :
    j+q+2<T p ∧ frob (physicalE p.n finalState)<p.delta/(2:ℝ)^10 ∧ ‖physicalB p.n finalState-A‖<p.delta/3 ∧
      ‖physicalB p.n finalState‖<2 ∧ G0 p<‖(physicalB p.n finalState).charpoly.discr‖ ∧
      (0<q → StoredRound p A base (j+q+2) finalState ∧
        ∃ (v : ℕ) (ready selected : MachineState),execute secondSelector v {finalState with pc:=0}=some selected ∧
          Halted secondSelector selected ∧ v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth ready+1)) ∧
          RoundObservation p A base (j+q+2) finalState ready selected) := by
  obtain ⟨cap,proxy,close,norm,disc,ledger⟩ := close_corrected_batch (next:=⟨physicalB p.n finalState,physicalE p.n finalState⟩)
    p acc old.seed old.ledger qcap starterProxy mat.error starter inside mat.small motion mat.simple pendingNZ starterDisc mat.retention gain
  refine ⟨cap,proxy,close,norm,disc,?_⟩
  intro nonempty
  have stored : StoredRound p A base (j+q+2) finalState := ⟨old.seed,ledger nonempty,⟨pending.B,pending.E,mat⟩,spans,normalized⟩
  exact ⟨stored,scan_stored_round stored controls⟩
end NLARootBatch.PricedIteration
end
