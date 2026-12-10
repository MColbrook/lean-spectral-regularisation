module

public import SpectralRegularisation.Implementation.RootBatchGrowingRootsAndCandidatesWork
public import SpectralRegularisation.Implementation.RootBatchGrowingFactorReferencePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
structure LoggedReference (p:Parameters)(k bank:ℕ)(X W:CMatrix p.n)(vals:Fin p.n→ℂ)(a:MachineState):Prop where
  dim:a.indices 130800=p.n
  n0:a.indices 180000=p.n
  count:a.indices 130802=k
  records:a.indices 131202=bank
  precision:a.indices 91010=p.L
  logLive:recordBase p.n bank (k+1)≤a.indices 31
  nodeLive:a.indices 131141+2*p.n≤a.indices 31
  xLive:a.indices 130803+2*p.n≤a.indices 31
  yLive:a.indices 130804+2*p.n≤a.indices 31
  XLive:a.indices 120002+2*p.n*p.n≤a.indices 31
  WLive:a.indices 120003+2*p.n*p.n≤a.indices 31
  xview:NLALocalIterationStoredReference.squareWords p.n (a.indices 120002) a.memory=X
  wview:NLALocalIterationStoredReference.squareWords p.n (a.indices 120003) a.memory=W
  nodes:lambdaVector p.n (a.indices 131141) a.memory=vals
  original:a.indices 120004=a.indices 131141
theorem LoggedReference.progress {p:Parameters}{k bank:ℕ}{X W:CMatrix p.n}{vals:Fin p.n→ℂ}{a f:MachineState}
    (h:LoggedReference p k bank X W vals a)(up:a.indices 31≤f.indices 31)
    (pre:∀x,x<a.indices 31 → f.memory x=a.memory x)
    (regs:∀j,j∈growingReferencePorts → f.indices j=a.indices j):LoggedReference p k bank X W vals f:=by
  have Xw:=regs 120002 (by decide);have Ww:=regs 120003 (by decide);have Lw:=regs 131141 (by decide)
  refine ⟨(regs _ (by decide)).trans h.dim,(regs _ (by decide)).trans h.n0,(regs _ (by decide)).trans h.count,
    (regs _ (by decide)).trans h.records,(regs _ (by decide)).trans h.precision,h.logLive.trans up,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Lw];exact h.nodeLive.trans up
  · rw [regs 130803 (by decide)];exact h.xLive.trans up
  · rw [regs 130804 (by decide)];exact h.yLive.trans up
  · rw [Xw];exact h.XLive.trans up
  · rw [Ww];exact h.WLive.trans up
  · rw [Xw];exact (square_before h.XLive pre).trans h.xview
  · rw [Ww];exact (square_before h.WLive pre).trans h.wview
  · rw [Lw];exact (nodes_before h.nodeLive pre).trans h.nodes
  · rw [regs 120004 (by decide),Lw];exact h.original
def logMatrix {n:ℕ}(X W:CMatrix n)(μ:Fin n→ℂ)(k b:ℕ)(mem:ℕ→ℝ):CMatrix n:=
  NLARootBatch.Log.currentMatrix (X*(diagonal μ+coord (storedTerm n b mem))*W) X W (recordBase n b 1) k mem
theorem log_matrix_before {n k b F:ℕ}(X W:CMatrix n)(μ:Fin n→ℂ){u v:ℕ→ℝ}(le0:recordBase n b (k+1)≤F)(pr:∀x,x<F → u x=v x):
    logMatrix X W μ k b u=logMatrix X W μ k b v:=by
  unfold logMatrix
  simp only [ledger_coords];rw [terms_before le0 pr]
end NLARootBatch.Log.Pack
end
