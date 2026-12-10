module

public import SpectralRegularisation.Implementation.RootBatchFrozenScoresAcrossPublicationWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedFrozenMarkerWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenCorrectedSpansWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Pairing
  NLARootBatch.ExactHead NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLALocalIterationCandidateData NLARootIndividualReference
  NLARootLocalStagePotential NLARootReferenceContinuation NLARootGeneralGenerator NLARootBatch.MixedReference
open scoped Matrix.Norms.L2Operator
def frozenCorrection {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=
  NLARootFrozenScoreGuard.guarded (advanceProgram sch 139996 139997)
theorem correct_stored_capped_count {q w r l d F G:ℕ}{p:Parameters}{D:SourceData p.n r l}
    {A:CMatrix p.n}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    (a:MachineState)(pc:a.pc=0)(head:HeadMemory D z pick lv R d F G a)(call:CallSource D z a)
    {score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}(frozen:FrozenMeasuredScores (p:=p) D score flags a)
    (stop:a.indices 114013≤a.indices 107700)(simple:Function.Injective D.eigenvals)
    (trial:rawMatrix a.memory (a.indices 193006) p.n p.n=D.B)
    (bt:a.indices 193006+2*(p.n*p.n)≤a.indices 31)(et:a.indices 187736+2*(p.n*p.n)≤a.indices 31)
    (tol:a.registers 90000=p.delta)(u:ℝ)(u0:0≤u)(small:u≤1)(near:∀i,‖z i-D.μ i‖≤u*D.H⁻¹^(100*p.n))
    (budget:‖D.B-A‖+u<p.delta/3):
    ∃ t f,execute (sequenceProgram (program (arrange 193006)) (frozenCorrection sch)) (13+1+t) a=some f ∧
      Halted (sequenceProgram (program (arrange 193006)) (frozenCorrection sch)) f ∧
      (t:ℝ)≤40+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      FrozenPayload p A f ∧ physicalE p.n f=rawMatrix a.memory (a.indices 187736) p.n p.n ∧
      Real.sqrt (frobeniusSquared (physicalB p.n f-D.B))≤u ∧
      (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖(physicalB p.n f).charpoly.discr‖:=by
  let b:=run (arrange 193006) a
  obtain ⟨ex,hb,inp,st,live,nodes,ptr,px,mem,re,ix⟩:=prepare_terminal_words a pc head call 193006 (by decide)
  have old:FrozenMeasuredScores (p:=p) D score flags b:=
    frozen.after_prefix (by change a.indices 31≤(run (arrange 193006) a).indices 31;rw [inp.B_eq])
      (fun _ _=>congrFun mem _) (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (congrFun re _)
  have cnt:flags.card≤paperM p.n p.depth:=by simpa only [frozen.count,frozen.allowed] using stop
  have fine(i:Fin p.n):‖vectorWords p.n b.memory (a.indices 113707) i-D.μ i‖≤u*D.H⁻¹^(100*p.n):=by rw [nodes];exact near i
  have bv:rawMatrix b.memory (b.indices 139996) p.n p.n=D.B:=by rw [ptr,mem];exact trial
  have bs:b.indices 139996+2*p.n*p.n≤a.indices 31:=by rw [ptr];simpa only [Nat.mul_assoc] using bt
  have es:b.indices 139997+2*p.n*p.n≤a.indices 31:=by rw [px];simpa only [Nat.mul_assoc] using et
  have ss:b.indices 114011+2*p.n≤a.indices 31:=old.span.trans (show b.indices 31≤a.indices 31 from inp.B_eq.le)
  obtain ⟨t,f,ef,hf,paid,_,ptol,inst⟩:=installed_frozen_packet p sch hq 139996 139997 (by decide) (by decide) adopt D b inp st live simple
    u u0 small fine score flags cnt old.observed old.lower bv bs es ss old.count old.threshold old.words A budget
  have spans:=guarded_frozen_spans p sch hq 139996 139997 (by decide) (by decide) adopt D b inp st live simple u u0 small fine bv bs es ef hf
  obtain ⟨v,g,eg,hg,_,_,_,_,_,_,_,_,_,_,ep,_,_,_,_,tiny,disc,_,_⟩:=guarded_frozen_advance p sch hq 139996 139997 (by decide) (by decide) adopt D b inp st live simple
    u u0 small fine score flags cnt old.observed old.lower bv bs es ss old.count old.threshold old.words
  have ident:=(execute_halted_trace_unique _ _ _ _ _ _ ef eg hf hg).2
  subst g
  refine ⟨t,relocateState (program (arrange 193006)).length f,execute_sequence _ _ _ _ _ _ _ ex hb ef,halted_sequence _ _ _ hf,paid,?_,?_,tiny,disc⟩
  · have packet:FrozenPayload p A f:=⟨⟨score,flags,inst,old.nonnegative,old.observed,cnt⟩,ptol.trans ((congrFun re 90000).trans tol),spans⟩
    exact ⟨⟨score,flags,⟨inst.dimension,inst.span,inst.close,inst.inverse,inst.diagonalization,inst.injective,inst.threshold,inst.scores,inst.count,inst.cap⟩,old.nonnegative,old.observed,cnt⟩,packet.tolerance,packet.spans⟩
  · change rawMatrix f.memory (f.indices 118000) p.n p.n=_
    rw [ep,px,mem]
end NLARootBatch.Log.Correction
end
