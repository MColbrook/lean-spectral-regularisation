module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchRankCommittedLibraryWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredCommitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
  NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter NLARootBatch.FinalQ
open scoped Matrix.Norms.L2Operator

open NLARootBatch.Log.Correction
open NLARootBatch.ActualTrial
theorem commit_scored_rank {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}
    (backend:UniformBackend)(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (r:b.Scored k a)(within:k<paperK p.n)(enough:a.indices 107700<a.indices 114013)
:
    ∃t f,execute (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) t {a with pc:=0}=some f ∧
      Halted (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) f ∧ b.Entry (k+1) f:=by
  let e:=r.entry
  let s:=r.incoming
  let g:=r.moment
  let G:=b.logBase
  let start:=b.staging
  let finish:=b.limit
  have refs:=e.libraries
  have get(i:ℕ)(hi:i∈sourceAndDirectoryPorts):g.indices i=s.indices i ∧ g.registers i=s.registers i := r.controls i hi
  have low: b.logBase≤b.staging:=by unfold ObservedBatch.staging recordBase;omega
  have upto:recordBase p.n b.logBase (k+2)≤b.staging:=by
    unfold ObservedBatch.staging recordBase;exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (show k+2≤paperK p.n+1 by omega)) _
  have st:b.staging≤b.limit:=by unfold ObservedBatch.limit;omega
  have room:b.limit≤s.indices 31:=by
    have d:b.limit≤s.indices 183040:=refs.boundaries.2.2.2
    have h:=refs.fact.tailLives false
    change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at h
    have f:=refs.fact.frontier
    change s.indices 183049≤s.indices 31 at f
    omega
  have anchor:a.indices 194050=s.indices 31:=((r.controlsAfterCount _ (by decide)).1.trans (get _ (by decide)).1).trans (e.reset.trans e.frontier.symm)
  have exr:=r.originalExit
  have lib:=refs.transport r.growth r.mem r.readPorts r.controls
  have rad:g.registers 106180=p.radius:=(get _ (by decide)).2.trans e.radius
  have size:g.indices 107700=paperM p.n p.depth:=(get _ (by decide)).1.trans e.threshold
  have mesh:g.registers 131163=penaltyMesh p:=(get _ (by decide)).2.trans e.mesh
  have hist:AcceptedLedger p b.startPoint ⟨r.source.B,proxyMatrix (physicalE p.n initial) (recordBase p.n b.logBase 1) k g.memory⟩ k r.source.eigenvals:=by
    rw [r.sameMatrix,r.samePoles,←e.proxy,←r.sameProxy,r.loggedProxy,e.proxy]
    exact e.ledger
  have book:LoggedReference p k b.logBase (physicalX p.n b.ref) (physicalW p.n b.ref) r.source.eigenvals g:=r.samePoles.symm ▸ r.log
  have x:g.indices 130803+2*p.n≤a.indices 194050:=by rw [anchor,(get _ (by decide)).1];exact e.log.xLive
  have y:g.indices 130804+2*p.n≤a.indices 194050:=by rw [anchor,(get _ (by decide)).1];exact e.log.yLive
  obtain ⟨initT,rs,setup,Ab,degree,prep,w,v,t,u,F,inputs,f,c,phase,run,halt,_,_,_,_,_,_,_,_,_,_,rank,patch,front,refAnchor,hdr,logNext,basesNext,phaseChoice,mb,me,earn⟩ :=
    commit_on_complete_measurement b.observation b.flagged r.source r.samePoles r.sameX r.sameW r.groups r.tails r.nodes r.selected r.near
      (r.height ▸ (le_rfl:H p≤(2:ℝ)^targetEnvelope p.n p.L)) exr.level r.measure exr.head.raw r.groupTop r.oldGroups r.directory size fast rad
      cp b.startPoint within rfl b.startClose b.startDiscriminant backend (physicalE p.n initial) (g.indices 180013) b.digits
      (anchor.symm ▸ upto.trans (st.trans room)) x y r.score r.tests enough.le r.controlsAfterCount
      book r.bases (upto.trans (st.trans (room.trans r.growth))) lib.signs r.pencil lib.penalty mesh r.source.referenceNorm b.digitBounds b.digitError hist
  have endFront:f.indices 31=s.indices 31:=front.trans anchor
  have word(i:ℕ)(hi:i∈libraryPorts sourceAndDirectoryPorts):f.indices i=s.indices i ∧ f.registers i=s.registers i:=by
    have test:∀i∈libraryPorts sourceAndDirectoryPorts,i∈continuingPorts++rankCommitPorts ∧ i<220000 ∧ i≠31 ∧ i≠194025 ∧ i≠194050 ∧ i∈sourceAndDirectoryPorts:=by decide +kernel
    obtain ⟨a0,a1,a2,a3,a4,a5⟩:=test _ hi
    have h:=hdr i a0 a1 a2 a3 a4
    exact ⟨h.1.trans (get i a5).1,h.2.trans (get i a5).2⟩
  have keep(i:ℕ)(hi:i∈persistentHeadPorts):f.indices i=s.indices i:=by
    have test:∀i∈persistentHeadPorts,i∈continuingPorts++rankCommitPorts ∧ i<220000 ∧ i≠31 ∧ i≠194025 ∧ i≠194050:=by decide +kernel
    obtain ⟨a0,a1,a2,a3,a4⟩:=test _ hi
    exact (hdr i a0 a1 a2 a3 a4).1.trans (r.readPorts i hi)
  have ends:recordBase p.n (recordBase p.n b.logBase 1) k+6*p.n+2≤b.limit:=by
    have z : recordBase p.n b.logBase (k+2)=recordBase p.n (recordBase p.n b.logBase 1) k+6*p.n+2:=by unfold recordBase;ring
    rw [←z];exact upto.trans st
  have begins:b.logBase≤recordBase p.n (recordBase p.n b.logBase 1) k:=by unfold recordBase;omega
  have d0:=refs.fact.tailLives false
  change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at d0
  have hi:=refs.fact.frontier
  change s.indices 183049≤s.indices 31 at hi
  have mem:=r.mem.after_accepted_record begins ends refs.boundaries.2.2.2 (show s.indices 183040≤s.indices 183049 by omega) hi r.growth patch
  have nf:=refs.after_accepted endFront.ge mem keep word
  have eword:physicalE p.n f=physicalE p.n s:=by
    unfold physicalE;rw [(word 118000 (by decide)).1]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem.before (by simpa only [Nat.mul_assoc] using refs.oldProxy)
  have logf:LoggedReference p (k+1) b.logBase (physicalX p.n b.ref) (physicalW p.n b.ref) (physicalValues p.n b.ref) f:=r.samePoles ▸ logNext
  have led:AcceptedLedger p b.startPoint (b.point (k+1) f) (k+1) (physicalValues p.n b.ref):=by
    rw [r.samePoles] at earn;exact earn
  exact ⟨_,f,run,halt,⟨nf,logf,basesNext,led,eword.trans e.proxy,(word _ (by decide)).1.trans e.first,
    (word _ (by decide)).2.trans e.radius,(word _ (by decide)).2.trans e.delta,(word _ (by decide)).2.trans e.mesh,
    (word _ (by decide)).1.trans e.threshold,(word _ (by decide)).1.trans e.cap,endFront.trans e.frontier,refAnchor.trans (anchor.trans e.frontier)⟩⟩
end NLARootBatch.Gather
end
