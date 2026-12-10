module

public import SpectralRegularisation.Implementation.RootBatchWholeGramLogPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryLogAndIntegerGramsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.ReferenceTransport
  NLARootBatch.ExactHead NLARootBatch.MomentConstruction NLAFFTClientReferenceCauchyPencilCharpolyValues
theorem log_and_cached_source {p:Parameters}{k G F d:ℕ}{D0 W:CMatrix p.n}{v:Fin p.n→ℂ}
    {levels:Fin p.n→ℕ}{A:Bool→CMatrix p.n}{a f:MachineState}
    (book:LoggedReference p k G D0 W v a)(head:ReferenceHeadView levels D0 W v A d F f)
    (growth:a.indices 31≤f.indices 31)(mem:∀y,y<a.indices 31 → f.memory y=a.memory y)
    (log:∀i∈oldLogPorts,f.indices i=a.indices i)(pole:f.indices 120004=a.indices 120004):
    LoggedReference p k G D0 W v f:=by
  have src:=head.source
  have nodes:f.indices 131141=a.indices 131141:=log _ (by decide)
  refine ⟨(log _ (by decide)).trans book.dim,head.dim,(log _ (by decide)).trans book.count,
    (log _ (by decide)).trans book.records,(log _ (by decide)).trans book.precision,book.logLive.trans growth,
    ?_,?_,?_,?_,?_,src.physical_right,src.physical_left,?_,pole.trans (book.original.trans nodes.symm)⟩
  · rw [nodes];exact book.nodeLive.trans growth
  · rw [log 130803 (by decide)];exact book.xLive.trans growth
  · rw [log 130804 (by decide)];exact book.yLive.trans growth
  · exact (Nat.le_add_right _ _).trans (src.right.trans src.live)
  · exact src.left.trans src.live
  · rw [nodes];exact (nodes_before book.nodeLive mem).trans book.nodes
end NLARootBatch.Log.Pack
end
