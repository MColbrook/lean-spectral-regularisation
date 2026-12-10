module

public import SpectralRegularisation.Implementation.RootBatchExecutedGeneralCorrectionWork
public import SpectralRegularisation.Implementation.RootBatchFullRestartControlFrameWork
public import SpectralRegularisation.Implementation.RootBatchResetOrdinaryControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Pairing
  NLARootBatch.ExactHead NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLALocalIterationCandidateData NLARootIndividualReference
  NLARootLocalStagePotential NLARootReferenceContinuation NLARootGeneralGenerator
open scoped Matrix.Norms.L2Operator
def installRank {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=sequenceProgram (program (arrange 193006)) (advanceProgram sch 139996 139997)
theorem routed_general_installation {q w r l d F G:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    (a:MachineState)(pc:a.pc=0)(head:HeadMemory D z pick lv R d F G a)(call:CallSource D z a)
    (trial:rawMatrix a.memory (a.indices 193006) p.n p.n=D.B)
    (bt:a.indices 193006+2*(p.n*p.n)≤a.indices 31)(et:a.indices 187736+2*(p.n*p.n)≤a.indices 31)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)):
    ∃ t f,execute (installRank sch) (13+1+t) a=some f ∧ Halted (installRank sch) f ∧
      (t:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      RestartData (p:=p) D.B (rawMatrix a.memory (a.indices 187736) p.n p.n) r f:=by
  let b:=run (arrange 193006) a
  obtain ⟨ex,hb,inp,st,live,node,ptr,proxy,mem,reg,ix⟩:=prepare_terminal_words a pc head call 193006 (by decide)
  have fine(i:Fin p.n):‖vectorWords p.n b.memory (a.indices 113707) i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n):=by rw [node];exact near i
  have bv:rawMatrix b.memory (b.indices 139996) p.n p.n=D.B:=by rw [ptr,mem];exact trial
  have bs:b.indices 139996+2*p.n*p.n≤a.indices 31:=by rw [ptr];simpa only [Nat.mul_assoc] using bt
  have es:b.indices 139997+2*p.n*p.n≤a.indices 31:=by rw [proxy];simpa only [Nat.mul_assoc] using et
  obtain ⟨t,f,ef,hf,time,ok⟩:=install_general_correction sch hq adopt D b inp st live simple scale fine bv bs es
  have ee:rawMatrix b.memory (b.indices 139997) p.n p.n=rawMatrix a.memory (a.indices 187736) p.n p.n:=by rw [mem,proxy]
  rw [ee] at ok
  exact ⟨t,_,execute_sequence (program (arrange 193006)) (advanceProgram sch 139996 139997) a b f 13 t ex hb ef,
    halted_sequence _ _ _ hf,time,ok.transport (f:=relocateState (program (arrange 193006)).length f) rfl (fun _ _=>rfl)⟩
end NLARootBatch.Log.Correction
end
