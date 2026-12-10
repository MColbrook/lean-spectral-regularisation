module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredLimitedCommitWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredScoredTariffWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCommitGuardClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredWholeSignedStepWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedPanelPhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankCommitWork
public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchRankCommittedLibraryWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredCommitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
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
open NLARootBatch.LocalTarget

theorem priced_scored_commit {p:Parameters}{A base:CMatrix p.n}{j k c:ℕ}{initial a:MachineState}
    (backend:UniformBackend)(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (r:b.Scored k a)(within:k<paperK p.n)(enough:a.indices 107700<a.indices 114013)
    (digits:Nat.clog 2 (a.indices 31+1)≤c*(p.L+1)):
    ∃ (t:ℕ) (f:MachineState),execute (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) t {a with pc:=0}=some f ∧
      Halted (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) f ∧ b.Entry (k+1) f ∧
      (t:ℝ)≤fullSignedCommitConstant backend c*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(paperM p.n p.depth))*(p.L:ℝ)^11:=by
  apply price_scored_commit_witness backend b cp fast r within enough digits
  let e:=r.entry
  let s:=r.incoming
  let g:=r.moment
  have refs:=e.libraries
  have get(i:ℕ)(hi:i∈sourceAndDirectoryPorts):g.indices i=s.indices i ∧ g.registers i=s.registers i := r.controls i hi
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
  have exr:=r.originalExit
  have lib:=refs.transport r.growth r.mem r.readPorts r.controls
  have rad:g.registers 106180=p.radius:=(get _ (by decide)).2.trans e.radius
  have size:g.indices 107700=paperM p.n p.depth:=(get _ (by decide)).1.trans e.threshold
  have mesh:g.registers 131163=penaltyMesh p:=(get _ (by decide)).2.trans e.mesh
  have hist:AcceptedLedger p b.startPoint ⟨r.source.B,proxyMatrix (physicalE p.n initial) (recordBase p.n b.logBase 1) k g.memory⟩ k r.source.eigenvals:=by
    rw [r.sameMatrix,r.samePoles,←e.proxy,←r.sameProxy,r.loggedProxy,e.proxy]
    exact e.ledger
  obtain ⟨mat,_,ep,_,_,_⟩:=hist.query_window cp fast within.le rfl b.startClose b.startDiscriminant
  have booked:recordBase p.n b.logBase (k+2)≤g.indices 31:=upto.trans (st.trans (room.trans r.growth))
  have window:recordBase p.n (recordBase p.n b.logBase 1) k+6*p.n+2≤g.indices 31:=by
    have eq:recordBase p.n (recordBase p.n b.logBase 1) k+6*p.n+2=recordBase p.n b.logBase (k+2):=by unfold recordBase;ring
    exact eq.symm ▸ booked
  have subHeader:∀i∈iterationMeasurePorts,a.indices i=g.indices i ∧ a.registers i=g.registers i:=fun i h=>r.controlsAfterCount i ((by decide +kernel : ∀j∈iterationMeasurePorts,j∈fullMeasurePorts) i h)
  have call:=limited_measured_commit_clock (p:=p) (A:=A) (current:=base) (j:=j) (r:=r.r) (l:=r.l) (G:=b.limit) (width:=r.width) (B:=b.logBase) (k:=k) (ref:=b.ref) (ready:=b.ready) (sel:=b.selected) (out:=r.groupState) (a:=g) (measured:=a)
        b.observation b.flagged r.source r.samePoles r.sameX r.sameW r.groups r.tails r.nodes r.selected r.near r.simple
        (r.height ▸ (le_rfl:H p≤(2:ℝ)^targetEnvelope p.n p.L)) mat exr.level r.measure exr.head.raw r.groupTop r.oldGroups r.directory size fast rad
        backend (physicalE p.n initial) (g.indices 180013) b.digits r.score r.tests enough.le subHeader lib.signs r.pencil lib.penalty mesh
        r.source.referenceNorm b.digitBounds b.digitError window ep hist.simple hist.floor
  rw [size] at call
  exact call
end NLARootBatch.Gather
end
