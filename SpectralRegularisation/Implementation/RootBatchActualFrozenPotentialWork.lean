module

public import SpectralRegularisation.Implementation.RootBatchCertifiedCappedResultMarkerWork
public import SpectralRegularisation.Implementation.RootIndividualRoundChargedStepWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentNumericalWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference NLARootBatch.PricedIteration NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator
theorem capped_result_gains {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s f:MachineState}
    (cp:IndividualCheckpoint p A base j s)(acc:accelerated p)(start current:Point p.n)
    (same:start.E=physicalE p.n s)(nz:current.B.charpoly.discr≠0)
    (starter:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p current)
    {u:ℝ}(result:CappedResult A current.B current.E u f):
    stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤stateEnergy p f ∧
      (0<k → stateEnergy p s+(k:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f):=by
  let old:Point p.n:=⟨physicalB p.n s,physicalE p.n s⟩
  let next:Point p.n:=⟨physicalB p.n f,physicalE p.n f⟩
  have seed:old.B.charpoly.discr≠0:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ old.B.charpoly_monic cp.stored.ledger.simple
  exact corrected_batch_gain p acc k old start current next seed nz same result.proxy starter result.retention gain
end NLARootBatch.Log.Correction
end
