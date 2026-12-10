module

public import SpectralRegularisation.Implementation.RootAssemblyMixedPricedRestartWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedActualIndividualWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootTerminalCompact
  NLARootIndividualReference NLARootRecurrentSelector NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem restart_general_batch_compact {p : Parameters} (acc : accelerated p) {A base : CMatrix p.n}
    {j q : ℕ} {original finalState : MachineState} (old : StoredRound p A base j original)
    (started pending : Point p.n) (qcap : q≤paperK p.n)
    (starterProxy : started.E=physicalE p.n original)
    (starter : frob (started.B-physicalB p.n original)≤eta p)
    (inside : frob ((pending.B-started.B)-(pending.E-started.E))≤(q:ℝ)*eta p)
    (motion : ‖pending.B-started.B‖≤2*(q:ℝ)*p.radius)
    (pendingNZ : pending.B.charpoly.discr≠0)
    (starterDisc : (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖started.B.charpoly.discr‖)
    (gain : potential p started+(q:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p pending)
    (here : Materialized p (physicalB p.n finalState) (physicalE p.n finalState) finalState)
    (proxy : physicalE p.n finalState=pending.E) (tiny:frob (physicalB p.n finalState-pending.B)≤eta p)
    (retained:(9/10:ℝ)*‖pending.B.charpoly.discr‖≤‖(physicalB p.n finalState).charpoly.discr‖) (spans : StoredSpans p.n finalState.indices)
    (normalized : InstalledNorms p finalState) (controls : RoundControls p finalState) (positive:0<q) :
    ∃ t f,execute restartCompact t {finalState with pc:=0}=some f ∧ Halted restartCompact f ∧
      IndividualCheckpoint p A base (j+q+2) f ∧ Layout p.n f ∧
      stateEnergy p original+(q:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f ∧
      t≤3000400*(p.n+1)^2*p.L := by
  obtain ⟨_,_,_,_,_,ledger⟩:=close_corrected_batch (next:=⟨physicalB p.n finalState,physicalE p.n finalState⟩) p acc old.seed old.ledger
    qcap starterProxy proxy starter inside tiny motion here.simple pendingNZ starterDisc retained gain
  have next:StoredRound p A base (j+q+2) finalState:=⟨old.seed,ledger positive,⟨_,_,here⟩,spans,normalized⟩
  obtain ⟨v,f,ex,hf,cp,layout,same,time⟩:=priced_restart_compact next controls
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n original).charpoly_monic old.ledger.simple
  have move:=(corrected_batch_gain p acc q ⟨physicalB p.n original,physicalE p.n original⟩ started pending
    ⟨physicalB p.n finalState,physicalE p.n finalState⟩ nz pendingNZ starterProxy proxy starterDisc retained gain).2 positive
  exact ⟨v,f,ex,hf,cp,layout,same ▸ move,time⟩
end NLARootBatch.PricedIteration
end

