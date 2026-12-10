module

public import SpectralRegularisation.Implementation.RootBatchSelectTrueExitWork
public import SpectralRegularisation.Implementation.RootBatchBothExitMatricesWithRankWork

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
theorem accepted_log_exit {q w r l d F G j k bank:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    {A base:CMatrix p.n}{original:MachineState}(cp:IndividualCheckpoint p A base j original)(acc:accelerated p)
    (s:MachineState)(pc:s.pc=0){score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}
    (src:ExitSource (p:=p) D z pick lv R d F G k bank s)(ref:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 s)
    (scores:FrozenMeasuredScores (p:=p) D score flags s)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (start:Point p.n)(upper:s.indices 107710=paperK p.n)(capped:k<paperK p.n → s.indices 114013≤s.indices 107700)(qcap:k≤paperK p.n)(same:start.E=physicalE p.n original)
    (first:frob (start.B-physicalB p.n original)≤eta p)(inside:frob ((D.B-start.B)-(proxyMatrix (physicalE p.n s) (recordBase p.n bank 1) k s.memory-start.E))≤(k:ℝ)*eta p)(motion:‖D.B-start.B‖≤2*(k:ℝ)*p.radius)
    (nz:D.B.charpoly.discr≠0)(starter:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p ⟨D.B,proxyMatrix (physicalE p.n s) (recordBase p.n bank 1) k s.memory⟩):
    ∃ t v u f, execute (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) ((t+1+v)+1+u) s=some f ∧
      Halted (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) f ∧ exitOutcome p A base j k original f ∧
      t≤trialClock q w p.n r l ∧ v≤NLAUniformThinProductRoot.rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 ∧
      (u:ℝ)≤100+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l))+
        (if k<paperK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ):=by
  obtain ⟨t,v,b,ex,hb,bt,et,data,_,rank,cap⟩:=logged_exit_matrices_and_rank sch hq s pc src ref scores
  let a:MachineState:={b with pc:=0}
  let E:=proxyMatrix (physicalE p.n s) (recordBase p.n bank 1) k s.memory
  have view:ExitMatrices (p:=p) D z pick lv R d F G score flags E a:=
    ⟨data.head.move (b:=a) le_rfl (fun _ _=>rfl) (fun _ _=>rfl),data.call.move (b:=a) (fun _ _=>rfl) le_rfl (fun _ _=>rfl),
      data.scores.after_prefix le_rfl (fun _ _=>rfl) rfl rfl rfl rfl,
      stored_matrix_transfer data.actual rfl le_rfl (fun _ _=>rfl),stored_matrix_transfer data.nominal rfl le_rfl (fun _ _=>rfl),data.level,data.radius,data.delta⟩
  have count(klt:k<paperK p.n):a.indices 114013≤a.indices 107700:=by
    have prev:=capped klt;rw [scores.count,scores.allowed] at prev;rw [view.scores.count,view.scores.allowed];exact prev
  obtain ⟨u,g,eg,hg,result,rate⟩:=chosen_return_from_matrices sch hq adopt cp acc a rfl view simple scale near start rank (cap.trans upper) count qcap same first inside motion nz starter gain
  let final:=relocateState (physicalExitMatrices sch).length g
  have outcome:exitOutcome p A base j k original final:=by
    rcases result with ⟨ended,checkpoint,layout,add⟩|⟨ended,frozen,tag,add⟩
    · have c:IndividualCheckpoint p A base (j+k+2) final ∧ NLARootTerminalCompact.Layout p.n final:=keep_checkpoint_pc checkpoint layout _
      exact Or.inl ⟨ended,c.1,c.2,add⟩
    · exact Or.inr ⟨ended,preserve_frozen_pc frozen _,tag,add⟩
  exact ⟨t,v,u,final,execute_sequence (physicalExitMatrices sch) (chooseExit sch) s b g _ _ ex hb eg,halted_sequence _ _ _ hg,outcome,bt,et,rate⟩
end NLARootBatch.Log.Correction
end
