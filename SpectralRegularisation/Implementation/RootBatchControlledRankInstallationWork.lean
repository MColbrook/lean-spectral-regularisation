module

public import SpectralRegularisation.Implementation.RootBatchRouteGeneralInstallationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Pairing
  NLARootBatch.ExactHead NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLALocalIterationCandidateData NLARootIndividualReference
  NLARootLocalStagePotential NLARootReferenceContinuation NLARootGeneralGenerator
open scoped Matrix.Norms.L2Operator
def installAndControl {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=sequenceProgram ordinaryControls (keepRoundControls (installRank sch))
theorem controlled_general_installation {q w r l d F G:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    (a:MachineState)(pc:a.pc=0)(head:HeadMemory D z pick lv R d F G a)(call:CallSource D z a)
    (trial:rawMatrix a.memory (a.indices 193006) p.n p.n=D.B)
    (bt:a.indices 193006+2*(p.n*p.n)≤a.indices 31)(et:a.indices 187736+2*(p.n*p.n)≤a.indices 31)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (acc:accelerated p)(lvl:a.indices 91010=p.L)(rad:a.registers 106180=p.radius)(delta:a.registers 90000=p.delta)
    (threshold:a.registers 114001=4*M p)(cap:a.indices 107700=paperM p.n p.depth):
    ∃ t f,execute (installAndControl sch) (6+1+(13+1+t+22)) a=some f ∧ Halted (installAndControl sch) f ∧
      (t:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      RestartData (p:=p) D.B (rawMatrix a.memory (a.indices 187736) p.n p.n) r f ∧ RoundControls p f:=by
  let b:=restoreControls a
  let c:MachineState:={b with pc:=0}
  obtain ⟨ex,hb,rc,mem,front,ix,reg⟩:=restore_ordinary_controls a pc acc lvl rad delta threshold cap
  have lower:a.indices 31≤c.indices 31:=front.ge
  have old(i:ℕ)(hi:i<a.indices 31):c.memory i=a.memory i:=congrFun mem i
  have hk(i:ℕ)(h:i∈sharedHeadPorts):c.indices i=a.indices i:=by
    simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  have ck(i:ℕ)(h:i∈callSourcePorts):c.indices i=a.indices i:=by
    simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  have trial':rawMatrix c.memory (c.indices 193006) p.n p.n=D.B:=by change rawMatrix b.memory (b.indices 193006) _ _=_;rw [mem,ix _ (by decide) (by decide)];exact trial
  have bt':c.indices 193006+2*(p.n*p.n)≤c.indices 31:=by change b.indices 193006+_≤b.indices 31;rw [ix _ (by decide) (by decide),front];exact bt
  have et':c.indices 187736+2*(p.n*p.n)≤c.indices 31:=by change b.indices 187736+_≤b.indices 31;rw [ix _ (by decide) (by decide),front];exact et
  obtain ⟨t,f,ef,hf,time,post⟩:=routed_general_installation sch hq adopt c rfl (head.move lower old hk) (call.move ck lower old) trial' bt' et' simple scale near
  obtain ⟨g,eg,hg,controls,live⟩:=keep_controls_after_correction (a:=b) rc ef hf post
  have ep:rawMatrix c.memory (c.indices 187736) p.n p.n=rawMatrix a.memory (a.indices 187736) p.n p.n:=by
    change rawMatrix b.memory (b.indices 187736) _ _=_;rw [mem,ix _ (by decide) (by decide)]
  rw [ep] at live
  exact ⟨t,_,execute_sequence ordinaryControls (keepRoundControls (installRank sch)) a b g 6 _ ex hb eg,
    halted_sequence _ _ _ hg,time,live.transport (f:=relocateState ordinaryControls.length g) rfl (fun _ _=>rfl),
    ⟨controls.level,controls.radius,controls.delta,controls.scanRadius,controls.threshold,controls.allowance⟩⟩
end NLARootBatch.Log.Correction
end
