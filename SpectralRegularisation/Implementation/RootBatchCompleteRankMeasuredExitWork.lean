module

public import SpectralRegularisation.Implementation.RootBatchCompleteRankCountPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentCountAndCacheHeadersWork
public import SpectralRegularisation.Implementation.RootBatchMeasurementsWithLiveExitSourceWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryLedgerWork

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
def completeRankReturn {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram fullRankMeasurement
  (sequenceProgram (physicalExitMatrices sch) (chooseExit sch))
theorem stop_from_complete_measurement {q w r l width d F G j k bank:ℕ}{p:Parameters}{D:SourceData p.n r l}
    {z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    {A base:CMatrix p.n}{original:MachineState}(cp:IndividualCheckpoint p A base j original)(acc:accelerated p)
    {s:MachineState}(pc:s.pc=0)(src:ExitSource (p:=p) D z pick lv R d F G k bank s)(ref:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 s)
    (source:RealMomentSource D z pick width s)(cap:s.indices 107700=paperM p.n p.depth)(upper:s.indices 107710=paperK p.n)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(matched:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(inj:Function.Injective z)(qcap:k≤paperK p.n)(start:Point p.n)
    (same:start.E=physicalE p.n original)(first:frob (start.B-physicalB p.n original)≤eta p)
    (retain:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (history:AcceptedLedger p start ⟨D.B,proxyMatrix (physicalE p.n s) (recordBase p.n bank 1) k s.memory⟩ k D.eigenvals):
    ∃h a score,execute fullRankMeasurement h s=some a ∧ Halted fullRankMeasurement a ∧
      h≤2000*(p.n+1)*(width+1)^2+15*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+42+7*fullMeasurePorts.length ∧
      FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset a ∧
      TargetCountWords D z pick width s a score ∧ (∀i∈fullMeasurePorts,a.indices i=s.indices i ∧ a.registers i=s.registers i) ∧
      ((k=paperK p.n ∨ a.indices 114013≤a.indices 107700) → ∃t v u f,
        execute (completeRankReturn sch) (h+1+((t+1+v)+1+u)) s=some f ∧ Halted (completeRankReturn sch) f ∧ exitOutcome p A base j k original f ∧
        t≤trialClock q w p.n r l ∧ v≤NLAUniformThinProductRoot.rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 ∧
        (u:ℝ)≤100+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l))+
          (if k<paperK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ)):=by
  obtain ⟨h,a,score,run,stop,time,sourceA,refA,scores,proxy,limit,_,_,words,hdr⟩:=measure_complete_rank_state pc src ref near inj source cap
  refine ⟨h,a,score,run,stop,time,scores,words,hdr,?_⟩
  intro branch
  let b:MachineState:={a with pc:=0}
  have sourceB:ExitSource (p:=p) D z pick lv R d F G k bank b:=
    ⟨sourceA.head.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl),sourceA.call.move (fun _ _=>rfl) le_rfl (fun _ _=>rfl),sourceA.dimension,sourceA.count,
      sourceA.bankAddress,sourceA.records,sourceA.proxySpan,sourceA.level,sourceA.radius,sourceA.delta⟩
  have refB:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 b:=stored_matrix_transfer refA rfl le_rfl (fun _ _=>rfl)
  have scored:FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset b:=scores.after_prefix le_rfl (fun _ _=>rfl) rfl rfl rfl rfl
  have useCap(hk:k<paperK p.n):b.indices 114013≤b.indices 107700:=branch.resolve_left (by omega)
  have historyB:AcceptedLedger p start ⟨D.B,proxyMatrix (physicalE p.n b) (recordBase p.n bank 1) k b.memory⟩ k D.eigenvals:=by
    change AcceptedLedger p start ⟨D.B,proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory⟩ k D.eigenvals
    rwa [proxy]
  obtain ⟨t,v,u,c,ex,hc,out,c1,c2,c3⟩:=accepted_log_exit sch hq adopt cp acc b rfl sourceB refB scored simple scale matched start
    (limit.trans upper) useCap qcap same first historyB.discrepancy historyB.motion historyB.simple retain historyB.gain
  let f:=relocateState fullRankMeasurement.length c
  have returned:exitOutcome p A base j k original f:=by
    rcases out with ⟨eq,ok,lay,gain⟩|⟨lt,freeze,marker,gain⟩
    · have end0:IndividualCheckpoint p A base (j+k+2) f ∧ NLARootTerminalCompact.Layout p.n f:=keep_checkpoint_pc ok lay _
      exact Or.inl ⟨eq,end0.1,end0.2,gain⟩
    · exact Or.inr ⟨lt,preserve_frozen_pc freeze _,marker,gain⟩
  exact ⟨t,v,u,f,execute_sequence _ _ _ _ _ _ _ run stop ex,halted_sequence _ _ _ hc,returned,c1,c2,c3⟩
end NLARootBatch.Log.Correction
end
