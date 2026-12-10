module

public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyArbitraryFrozenQualityWork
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

/-- The physically installed right and left bases and nodes refer to the
same frozen unflagged labels after the reference changes. -/
theorem advance_frozen_quality {q R r s m lambda qp F S query X W B:ℕ} (p:Parameters)
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (trial proxy:ℕ) (ht:trial≤140000) (hp:proxy≤140000) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    (D:SourceData p.n r s) (a:MachineState) (inp:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (st:Stored D lambda qp F S X W a) (live:Live p.n r s lambda qp F S query X W B) (inj:Function.Injective D.eigenvals)
    (η:ℝ) (hη:0≤η) (hu:η≤1) (fine:∀ i,‖vectorWords p.n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (score:Fin p.n→ℝ) (flags:Finset (Fin p.n)) (count:flags.card≤m)
    (observed:∀ i,i∈flags ↔ 4*M p<score i) (accuracy:∀ i,trueRatio D i/4≤score i)
    (trSpan:a.indices trial+2*p.n*p.n≤B):
    ∃ (u:ℕ) (f:MachineState),execute (advanceProgram sch trial proxy) u {a with pc:=0}=some f ∧
      Halted (advanceProgram sch trial proxy) f ∧
      let xp:=rawMatrix f.memory (f.indices 120002) p.n p.n
      let wp:=rawMatrix f.memory (f.indices 120003) p.n p.n
      let z:=vectorWords p.n f.memory (f.indices 120004)
      p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,trueRatio D i≤16*M p ∧
        ‖basisProjector xp wp i‖/nearestGap z i<24*M p ∧ ‖basisProjector xp wp i‖/nearestGap z i<Q p:=by
  let code:=sourceCorrectionProgram sch
  obtain ⟨t,b,ex,hb,ct,pref,tp,ep,dim,qw,lo,hi,xs,ws,ending,wx,xw,diag,tiny,ret,_,rank⟩:=
    protected_correction sch adopt D a trial proxy ht hp inp st live inj η hη hu fine
  obtain ⟨t',b',ex',hh',quality⟩:=protected_frozen_quality p sch hq trial proxy ht hp D a inp st live inj η hη hu fine
    score flags count observed accuracy
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ex ex' hb hh').2
  rw [←same] at quality
  have maxB:B≤bank b 54:=by omega
  have tr:b.indices (base code)+2*p.n*p.n≤bank b 54:=by rw [tp];exact trSpan.trans maxB
  obtain ⟨k,d,ed,hd,ck,buf,n0,fr,db,dx,dw,dv,de,dc⟩:=install_reference code b p.n dim tr ending.le
  let f:=relocateState (protectProgram sch trial proxy).length d
  have run:=execute_sequence _ _ _ _ _ _ _ ex hb ed
  have halt:=halted_sequence (protectProgram sch trial proxy) (reentryProgram code) d hd
  have xv:=rawMatrix_prefix (bank b 54) (b.indices 129011) p.n p.n b d buf (by omega)
  have wv:=rawMatrix_prefix (bank b 54) (bank b 45) p.n p.n b d buf (by omega)
  have zv:vectorWords p.n d.memory query=vectorWords p.n b.memory query:=nodeVector_prefix (bank b 54) query p.n b d buf (live.query.trans maxB)
  refine ⟨_,f,run,halt,?_⟩
  dsimp only [f,relocateState]
  rw [dx,dw,dv,qw,xv,wv,zv]
  exact quality
end NLARootReferenceContinuation
end
