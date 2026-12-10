module

public import SpectralRegularisation.Implementation.RootBatchRankSourceSpatialPortGuardWork
public import SpectralRegularisation.Implementation.RootBatchOriginalTrialAndExitStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.ExactHead NLARootBatch.Pairing NLARootLocalStagePotential
  NLARootBatch.ReferenceStarter NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem exit_source_from_rank {p:Parameters}{k B r l d F G:ℕ}{a f:MachineState}
    {X W:CMatrix p.n}{v:Fin p.n→ℂ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}
    {lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (book:LoggedReference p k B X W v a)(head:HeadMemory D z pick lv R d F G f)(call:CallSource D z f)
    (up:a.indices 31≤f.indices 31)(span:a.indices 118000+2*(p.n*p.n)≤a.indices 31)
    (rad:a.registers 106180=p.radius)(delta:a.registers 90000=p.delta)
    (keep:∀i∈sourceToAtlasPorts,f.indices i=a.indices i ∧ f.registers i=a.registers i):
    ExitSource (p:=p) D z pick lv R d F G k B f:=by
  refine ⟨head,call,(keep _ (by decide)).1.trans book.dim,(keep _ (by decide)).1.trans book.count,
    (keep _ (by decide)).1.trans book.records,book.logLive.trans up,?_,(keep _ (by decide)).1.trans book.precision,
    (keep _ (by decide)).2.trans rad,(keep _ (by decide)).2.trans delta⟩
  rw [(keep 118000 (by decide)).1];exact span.trans up
end NLARootBatch.Log.Correction
end
