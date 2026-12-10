module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceStarter.ObservedBatch
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
def for_original_checkpoint {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s a:MachineState}
    (b:ObservedBatch p A base j a)(B:physicalB p.n a=physicalB p.n s)(E:physicalE p.n a=physicalE p.n s):
    ObservedBatch p A base j s:=
  {b with
    startClose:=B ▸ b.startClose
    startDiscriminant:=B ▸ b.startDiscriminant
    digitError:=by simpa only [←E] using b.digitError}

theorem entry_for_original_checkpoint {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s a out:MachineState}
    (b:ObservedBatch p A base j a)(B:physicalB p.n a=physicalB p.n s)(E:physicalE p.n a=physicalE p.n s)(entry:b.Entry k out):
    (b.for_original_checkpoint B E).Entry k out:=by
  refine ⟨entry.libraries,entry.log,entry.bases,?_,entry.proxy.trans E,entry.first,entry.radius,entry.delta,entry.mesh,
    entry.threshold,entry.cap,entry.frontier,entry.reset⟩
  simpa only [for_original_checkpoint,startPoint,point,E] using entry.ledger
end NLARootBatch.ReferenceStarter.ObservedBatch
end
