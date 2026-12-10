module

public import SpectralRegularisation.Implementation.RootBatchBothActualExitMatricesWork
public import SpectralRegularisation.Implementation.RootBatchControlledRankInstallationWork
public import SpectralRegularisation.Implementation.RootBatchGeneralCompactRestartWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Pack NLARootBatch.MixedReference NLARootGeneralGenerator NLARootBatch.PricedIteration NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator
theorem keep_checkpoint_pc {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(h:IndividualCheckpoint p A base j s)(lay:NLARootTerminalCompact.Layout p.n s)(pc:ℕ):
    IndividualCheckpoint p A base j {s with pc:=pc} ∧ NLARootTerminalCompact.Layout p.n {s with pc:=pc}:=by
  obtain ⟨b,r,f,obs,flag,X,W,V⟩:=h.prediction
  exact ⟨⟨stored_round_frame h.stored (s:={s with pc:=pc}) rfl (fun _ _=>rfl),
    ⟨h.controls.level,h.controls.radius,h.controls.delta,h.controls.scanRadius,h.controls.threshold,h.controls.allowance⟩,
    b,r,f,obs,flag,X,W,V⟩,⟨lay.dimension,lay.proxy,lay.right,lay.inverse,lay.nodes,lay.current,lay.front⟩⟩
theorem full_batch_return_from_matrices {q w r l d F G j k:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    {A base:CMatrix p.n}{original:MachineState}(cp:IndividualCheckpoint p A base j original)(acc:accelerated p)
    (s:MachineState)(pc:s.pc=0){E:CMatrix p.n}{score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}
    (data:ExitMatrices (p:=p) D z pick lv R d F G score flags E s)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (start:Point p.n)(positive:0<k)(qcap:k≤paperK p.n)(same:start.E=physicalE p.n original)
    (first:frob (start.B-physicalB p.n original)≤eta p)(inside:frob ((D.B-start.B)-(E-start.E))≤(k:ℝ)*eta p)(motion:‖D.B-start.B‖≤2*(k:ℝ)*p.radius)
    (nz:D.B.charpoly.discr≠0)(starter:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p ⟨D.B,E⟩):
    ∃ t v f, execute (sequenceProgram (installAndControl sch) restartCompact) ((6+1+(13+1+t+22))+1+v) s=some f ∧
      Halted (sequenceProgram (installAndControl sch) restartCompact) f ∧
      (t:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      v≤3000400*(p.n+1)^2*p.L ∧ IndividualCheckpoint p A base (j+k+2) f ∧ NLARootTerminalCompact.Layout p.n f ∧
      stateEnergy p original+(k:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f:=by
  obtain ⟨t,b,ex,hb,paid,ins,ctrl⟩:=controlled_general_installation sch hq adopt s pc data.head data.call data.actual.words
    (by simpa only [Nat.mul_assoc] using data.actual.live) (by simpa only [Nat.mul_assoc] using data.nominal.live)
    simple scale near acc data.level data.radius data.delta data.scores.threshold data.scores.allowed
  obtain ⟨v,f,ef,hf,checkpoint,layout,work,time⟩:=restart_general_batch_compact acc cp.stored start ⟨D.B,E⟩ qcap same first inside motion nz starter gain
    ins.installed (ins.error.trans data.nominal.words) ins.small ins.retention ins.spans ins.norms ctrl positive
  let final:=relocateState (installAndControl sch).length f
  have finalC:IndividualCheckpoint p A base (j+k+2) final ∧ NLARootTerminalCompact.Layout p.n final:=keep_checkpoint_pc checkpoint layout _
  exact ⟨t,v,final,execute_sequence (installAndControl sch) restartCompact s b f _ v ex hb ef,halted_sequence _ _ _ hf,paid,time,finalC.1,finalC.2,work⟩
end NLARootBatch.Log.Correction
end
