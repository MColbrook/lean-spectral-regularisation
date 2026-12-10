module

public import SpectralRegularisation.Implementation.RootBatchRestoreGrowingQueryPortsWork
public import SpectralRegularisation.Implementation.RootBatchGrowingQueryGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootGeneralCandidate NLARootBatch.Pairing NLARootLocalStagePotential NLARootBatch.Gather
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
theorem relocateCallSource {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState} (h:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=
  ⟨h.order,h.right,h.left,h.lambda,h.q,h.f,h.sh,h.queries,h.words,h.target⟩
theorem relocateAdjSources {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {p:Selected D z} {a:MachineState} (h:AbsoluteAdjugateSources D z p a) (k:ℕ):
    AbsoluteAdjugateSources D z p (relocateState k a):=⟨h.rightWidth,h.leftWidth,h.rawR,h.rawL,h.R,h.L⟩
def restoringCofactors:=sequenceProgram (program restoreQueryPorts) actualFastCofactors
theorem cofactor_after_root {p:Parameters}{r l:ℕ}(D D':SourceData p.n r l)(a b:MachineState)(pc:b.pc=0)
    (rc:a.indices 180000=p.n)(r0:a.indices 181210=r)(l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) (a.indices 120002) (a.indices 120003) a)
    (live:Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) 0 (a.indices 120002) (a.indices 120003) (a.indices 31))
    (source:D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀)
    (high:∀k,k∈sourceQueryPorts → b.indices k=a.indices k)(room:a.indices 31≤b.indices 31)
    (pre:∀x,x<a.indices 31 → b.memory x=a.memory x)(span:b.indices 96081+2*p.n≤b.indices 31)
    (fine:∀i,‖NLAPolynomialDegree.readComplex b.memory (b.indices 96081) i.val-D'.μ i‖≤eta p*D'.H⁻¹^(100*p.n)):
    let z:=vectorWords p.n b.memory (b.indices 96081)
    ∃ (t:ℕ) (f:MachineState) (pick:Selected D' z),execute restoringCofactors t b=some f ∧ Halted restoringCofactors f ∧
      t≤fastCofactorClock p.n r l (b.indices 96081)+4 ∧ CallSource D' z f ∧ AbsoluteAdjugateSources D' z pick f ∧
      b.indices 31≤f.indices 31 ∧ (∀x,x<b.indices 31 → f.memory x=b.memory x) ∧ Function.Injective z ∧
      (∀ i,‖z i-D'.μ i‖≤D'.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D'.eigenvals j:=by
  intro z
  obtain ⟨route,halt,core,query,mem,_,restore⟩:=restore_query_ports b pc
  let c:={run restoreQueryPorts b with pc:=0}
  have old:Prefix (a.indices 31) a c:=fun x hx=>(congrFun mem x).trans (pre x hx)
  have same(k:ℕ)(keep:k∈sourceQueryPorts)(k17:k≠17)(k4:k≠4)(kz:k≠113707):c.indices k=a.indices k:=
    (restore k k4 k17 kz).trans (high k keep)
  have cL:c.indices 120004=a.indices 120004:=same _ (by decide) (by decide) (by decide) (by decide)
  have cQ:c.indices 181212=a.indices 181212:=same _ (by decide) (by decide) (by decide) (by decide)
  have cS:c.indices 181213=a.indices 181213:=same _ (by decide) (by decide) (by decide) (by decide)
  have cX:c.indices 120002=a.indices 120002:=same _ (by decide) (by decide) (by decide) (by decide)
  have cW:c.indices 120003=a.indices 120003:=same _ (by decide) (by decide) (by decide) (by decide)
  have cF:c.indices 17=a.indices 187610:=core.trans (high _ (by decide))
  have fr:c.indices 31=b.indices 31:=restore 31 (by decide) (by decide) (by decide)
  have cZ:c.indices 113707=b.indices 96081:=query
  obtain ⟨mu,qs,fs,ss,xs,ws⟩:=source
  have words:Stored D' (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 120002) (c.indices 120003) c:=by
    rw [cL,cQ,cF,cS,cX,cW]
    exact ⟨(nodeVector_prefix _ _ _ _ _ old live.nodes).trans (stored.nodes.trans mu.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.q).trans (stored.q.trans qs.symm),(rawMatrix_prefix _ _ _ _ _ _ old live.f).trans (stored.f.trans fs.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.leftFactor).trans (stored.leftFactor.trans ss.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.x).trans (stored.x.trans xs.symm),(rawMatrix_prefix _ _ _ _ _ _ old live.w).trans (stored.w.trans ws.symm)⟩
  have spans:Live p.n r l (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 113707) (c.indices 120002) (c.indices 120003) (c.indices 31):=by
    rw [cL,cQ,cF,cS,cX,cW,cZ,fr];exact ⟨live.nodes.trans room,live.q.trans room,live.f.trans room,live.leftFactor.trans room,span,live.x.trans room,live.w.trans room⟩
  have nodes:vectorWords p.n c.memory (c.indices 113707)=z:=by rw [cZ];change vectorWords p.n (run restoreQueryPorts b).memory _=_;rw [mem]
  obtain ⟨near,inj,away,_⟩:=growing_query_geometry D' z fine
  obtain ⟨t,f,pick,ex,done,time,caller,coeff,top,keep,_⟩:=actual_fast_cofactor_producer D' z c rfl
    ((same _ (by decide) (by decide) (by decide) (by decide)).trans rc) ((same _ (by decide) (by decide) (by decide) (by decide)).trans r0)
    ((same _ (by decide) (by decide) (by decide) (by decide)).trans l0) words spans nodes away
  rw [cZ] at time
  exact ⟨_,_,pick,execute_sequence (program restoreQueryPorts) actualFastCofactors _ _ _ _ _ route halt ex,halted_sequence _ _ _ done,
    by change 3+1+t≤_;omega,relocateCallSource caller _,relocateAdjSources coeff _,fr.symm.trans_le top,fun x hx=>(keep x (by rw [fr];exact hx)).trans (congrFun mem x),inj,near,away⟩
end NLARootBatch.Log.Pack
end
