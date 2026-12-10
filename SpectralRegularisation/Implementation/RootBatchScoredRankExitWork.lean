module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Pack NLARootBatch.MixedReference NLARootGeneralGenerator NLARootBatch.PricedIteration NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ReferenceStarter
theorem return_from_scored_rank {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}
    {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    (b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (r:b.Scored k a)(originalPoles:Function.Injective (physicalValues p.n b.ref))(qcap:k≤paperK p.n)(branch:k=paperK p.n ∨ a.indices 114013≤a.indices 107700):
    ∃t v u f,execute (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) ((t+1+v)+1+u) {a with pc:=0}=some f ∧
      Halted (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) f ∧ exitOutcome p A base j k initial f ∧
      t≤trialClock q w p.n r.r r.l ∧ v≤NLAUniformThinProductRoot.rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 ∧
      (u:ℝ)≤100+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r.r r.l)+cofactorWeight p.n (max r.r r.l))+
        (if k<paperK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ):=by
  let f:MachineState:={a with pc:=0}
  have e:=r.returnedExit
  have asExit:ExitSource (p:=p) r.source r.nodes r.selected b.levels (fun side=>if side then b.V else b.R)
       b.cut (r.groupState.indices 180013) (r.groupState.indices 31) k b.logBase f:=
    ⟨e.head.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl),e.call.move (fun _ _=>rfl) le_rfl (fun _ _=>rfl),
      e.dimension,e.count,e.bankAddress,e.records,e.proxySpan,e.level,e.radius,e.delta⟩
  have asMat:StoredMatrix (r.source.X₀*diagonal r.source.eigenvals*r.source.W₀) 120001 f:=⟨r.baseline.live,r.baseline.words⟩
  have scores:=r.frozen.after_prefix (b:=f) le_rfl (fun _ _=>rfl) rfl rfl rfl rfl
  have upper:f.indices 107710=paperK p.n:=((r.controlsAfterCount _ (by decide)).1.trans (r.controls _ (by decide)).1).trans r.entry.cap
  have hist:AcceptedLedger p b.startPoint ⟨r.source.B,proxyMatrix (physicalE p.n f) (recordBase p.n b.logBase 1) k f.memory⟩ k r.source.eigenvals:=by
    change AcceptedLedger p b.startPoint ⟨r.source.B,proxyMatrix (physicalE p.n a) (recordBase p.n b.logBase 1) k a.memory⟩ k r.source.eigenvals
    rw [r.proxyAfterCount,r.loggedProxy,r.entry.proxy,r.sameMatrix,r.samePoles]
    exact r.entry.ledger
  exact accepted_log_exit sch hq adopt cp fast f rfl asExit asMat scores
    (r.samePoles.symm ▸ originalPoles) r.height r.matchedRoots b.startPoint upper (fun hk=>branch.resolve_left (by omega)) qcap rfl b.startClose
    hist.discrepancy hist.motion hist.simple b.startDiscriminant hist.gain
end NLARootBatch.Log.Correction
end
