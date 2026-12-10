module

public import SpectralRegularisation.Implementation.RootBatchRankSourceSpatialPortGuardWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilDataTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.ReferenceStarter NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem pencil_from_rank_source {p:Parameters}{r l k B:ℕ}{a f:MachineState}{X W:CMatrix p.n}{v:Fin p.n→ℂ}
    (D:SourceData p.n r l)(book:LoggedReference p k B X W v a)(before:BasesBeforeLog p.n B a)
    (mat:D.B=logMatrix X W v k B a.memory)(same:D.eigenvals=v)
    (events:a.indices 130801=recordBase p.n B 1)(rad:a.registers 106180=p.radius)(delta:a.registers 90000=p.delta)
    (up:a.indices 31≤f.indices 31)(keep:∀i∈sourceToAtlasPorts,f.indices i=a.indices i ∧ f.registers i=a.registers i)
    (pre:∀x,x<recordBase p.n B (k+1) → f.memory x=a.memory x):
    StoredPencilEntries p D X W B k f:=by
  have minB:B≤recordBase p.n B (k+1):=by unfold recordBase;omega
  have st:=book.logLive.trans up
  refine ⟨(keep _ (by decide)).1.trans book.dim,(keep _ (by decide)).1.trans book.count,
    (keep _ (by decide)).1.trans book.records,(keep _ (by decide)).1.trans events,st,?_,?_,?_,
    (keep _ (by decide)).2.trans rad,(keep _ (by decide)).1.trans book.precision,(keep _ (by decide)).2.trans delta⟩
  · rw [(keep 131141 (by decide)).1];exact book.nodeLive.trans up
  · rw [(keep 131141 (by decide)).1,same]
    exact (nodes_before (before.nodes.trans minB) pre).trans book.nodes
  · rw [same];exact (log_matrix_before X W v le_rfl pre).trans mat.symm
end NLARootBatch.Log.Pack
end
