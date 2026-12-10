module

public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyInstalledFrozenQualityWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenScoreGuardWork
public import SpectralRegularisation.Implementation.RootGeneralPhysicalReentryWork
public import SpectralRegularisation.Implementation.RootAdvanceBasisWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralGenerator NLARootGeneralCandidate NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
  NLARootReferenceSavedPointers NLARootBatch NLARootLocalStagePotential NLASpectralBounds
open NLAFFTClientStoredCandidateMatrixPrefix
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

/-- The corrected matrix, eigensystem, cutoff, original score words, and
original count all occur together in the final RAM state. -/
theorem guarded_frozen_advance {q R r s m lambda qp F S query X W B:ℕ} (p:Parameters)
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (trial proxy:ℕ) (ht:trial≤140000) (hp:proxy≤140000) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    (D:SourceData p.n r s) (a:MachineState) (inp:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (st:Stored D lambda qp F S X W a) (live:Live p.n r s lambda qp F S query X W B) (inj:Function.Injective D.eigenvals)
    (η:ℝ) (hη:0≤η) (hu:η≤1) (fine:∀ i,‖vectorWords p.n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (score:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (count:flags.card≤m)
    (observed:∀ i,i∈flags ↔ 4*M p<score i) (accuracy:∀ i,trueRatio D i/4≤score i)
    (trialData:rawMatrix a.memory (a.indices trial) p.n p.n=D.B)
    (trSpan:a.indices trial+2*p.n*p.n≤B) (prSpan:a.indices proxy+2*p.n*p.n≤B)
    (scoreSpan:a.indices 114011+2*p.n≤B) (bad:a.indices 114013=flags.card)
    (threshold:a.registers 114001=4*M p)
    (words:∀ i:Fin p.n,NLAPolynomialDegree.readComplex a.memory (a.indices 114011) i.val=((score i)^2:ℝ)):
    ∃ (u:ℕ) (f:MachineState),execute (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) u {a with pc:=0}=some f ∧
      Halted (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) f ∧
      (u:ℝ)≤40+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r s)+cofactorWeight p.n (max r s)) ∧
      Prefix B a f ∧ f.registers 90000=a.registers 90000 ∧ f.registers 114001=4*M p ∧
      f.indices 114013=flags.card ∧ f.indices 114011=a.indices 114011 ∧
      (∀ i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((score i)^2:ℝ)) ∧
      let xp:=rawMatrix f.memory (f.indices 120002) p.n p.n
      let wp:=rawMatrix f.memory (f.indices 120003) p.n p.n
      let current:=rawMatrix f.memory (f.indices 120001) p.n p.n
      let z:=vectorWords p.n f.memory (f.indices 120004)
      f.indices 0=p.n ∧ f.indices 120001+2*p.n*p.n=f.indices 31 ∧ f.indices 120004=query ∧
      rawMatrix f.memory (f.indices 118000) p.n p.n=rawMatrix a.memory (a.indices proxy) p.n p.n ∧
      wp*xp=1 ∧ xp*wp=1 ∧ current=xp*diagonal z*wp ∧ (current-D.B).rank≤r ∧
      Real.sqrt (frobeniusSquared (current-D.B))≤η ∧ (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖current.charpoly.discr‖ ∧
      p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,trueRatio D i≤16*M p ∧
        ‖basisProjector xp wp i‖/nearestGap z i<24*M p ∧ ‖basisProjector xp wp i‖/nearestGap z i<Q p:=by
  obtain ⟨v,b,eb,hb,cost,buffer,nw,span,qw,proxyout,wx,xw,diag,rk,tiny,disc⟩:=
    advance sch adopt D a trial proxy ht hp inp st live inj η hη hu fine trialData trSpan prSpan
  obtain ⟨v',b',eq,hq',good⟩:=advance_frozen_quality p sch hq trial proxy ht hp adopt D a inp st live inj η hη hu fine
    score flags count observed accuracy trSpan
  have ident:=(execute_halted_trace_unique _ _ _ _ _ _ eb eq hb hq').2
  rw [←ident] at good
  obtain ⟨f,ef,hf,mem,tol,thresh,ptr,cnt,low⟩:=NLARootFrozenScoreGuard.guarded_run (advanceProgram sch trial proxy) a b v eb hb
  have pref:Prefix B a f:=by intro i hi;rw [mem];exact buffer i hi
  have word (i:Fin p.n):NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((score i)^2:ℝ):=by
    rw [ptr,←words i]
    unfold NLAPolynomialDegree.readComplex
    have hi:=i.isLt
    rw [pref _ (by omega),pref _ (by omega)]
  refine ⟨_,f,ef,hf,?_,pref,tol,thresh.trans threshold,cnt.trans bad,ptr,word,?_⟩
  · push_cast at cost ⊢
    linarith only [cost]
  · dsimp only
    rw [mem,low 0 (by decide) (by decide) (by decide),low 31 (by decide) (by decide) (by decide),
      low 120001 (by decide) (by decide) (by decide),low 120002 (by decide) (by decide) (by decide),
      low 120003 (by decide) (by decide) (by decide),low 120004 (by decide) (by decide) (by decide),
      low 118000 (by decide) (by decide) (by decide)]
    exact ⟨nw,span,qw,proxyout,wx,xw,diag,rk,tiny,disc,good⟩
end NLARootReferenceContinuation
end
