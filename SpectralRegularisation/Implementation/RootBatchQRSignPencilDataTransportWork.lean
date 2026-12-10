module

public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilIndexFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPencilRealFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000
namespace NLARootBatch.Log.Pack
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAFFTClientReferenceCauchyPencilPairProgram NLAExternalUniformMatrixBackend
  NLABalancedRecoveryStageSequence NLARootBatch.Proxy NLARootBatch.Gather NLARootBatch.Packed NLARootBatch.Log
structure StoredPencilEntries {r l : ℕ} (p : Parameters) (D : SourceData p.n r l) (X W : CMatrix p.n) (B k : ℕ) (s : MachineState):Prop where
  dim : s.indices 130800=p.n
  count : s.indices 130802=k
  bank : s.indices 131202=B
  book : s.indices 130801=recordBase p.n B 1
  live : recordBase p.n B (k+1)≤s.indices 31
  nodes : s.indices 131141+2*p.n≤s.indices 31
  roots : lambdaVector p.n (s.indices 131141) s.memory=D.eigenvals
  current : currentMatrix (X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B s.memory))*W) X W (recordBase p.n B 1) k s.memory=D.B
  radius : s.registers 106180=p.radius
  level : s.indices 91010=p.L
  delta : s.registers 90000=p.delta

theorem StoredPencilEntries.transport {r l B k : ℕ} {p:Parameters} {D : SourceData p.n r l} {X W : CMatrix p.n} {a f:MachineState}
    (h : StoredPencilEntries p D X W B k a) (grow : a.indices 31≤f.indices 31) (mem : ∀ i,i<a.indices 31 → f.memory i=a.memory i)
    (ports : ∀ j,j∈heldPencilIndices → f.indices j=a.indices j) (reals : ∀ j,j∈heldPencilReals → f.registers j=a.registers j):
    StoredPencilEntries p D X W B k f:=by
  have pn:=ports 131141 (by decide)
  have old : recordBase p.n (recordBase p.n B 1) k≤a.indices 31:=by rw [record_shift];exact h.live
  have same := old_record_frame f.memory a.memory mem h.live (show 0<k+1 by omega)
  have seed : storedTerm p.n B f.memory=storedTerm p.n B a.memory:=by simpa only [recordBase,Nat.mul_zero,Nat.add_zero] using same
  let B0:=X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B a.memory))*W
  have hist:=(prior_matrices_frame B0 B0 X W f.memory a.memory mem old).1
  refine ⟨(ports 130800 (by decide)).trans h.dim,(ports 130802 (by decide)).trans h.count,(ports 131202 (by decide)).trans h.bank,
    (ports 130801 (by decide)).trans h.book,h.live.trans grow,by rw [pn];exact h.nodes.trans grow,?_,?_,
    (reals 106180 (by decide)).trans h.radius,(ports 91010 (by decide)).trans h.level,(reals 90000 (by decide)).trans h.delta⟩
  · rw [pn,←h.roots];funext j;exact read_before _ _ mem h.nodes j
  · rw [seed];exact hist.trans h.current

theorem StoredPencilEntries.proxy_same {r l B k : ℕ} {p:Parameters} {D : SourceData p.n r l} {X W : CMatrix p.n} {a f:MachineState}
    (h : StoredPencilEntries p D X W B k a) (mem : ∀ i,i<a.indices 31 → f.memory i=a.memory i) (E:CMatrix p.n):
    proxyMatrix E (recordBase p.n B 1) k f.memory=proxyMatrix E (recordBase p.n B 1) k a.memory:=
  (prior_matrices_frame E E X W f.memory a.memory mem (by rw [record_shift];exact h.live)).2
end NLARootBatch.Log.Pack
end
