module

public import SpectralRegularisation.Implementation.RootBatchRetainedExecutionWork
public import SpectralRegularisation.Implementation.RootAssemblyInstalledFrozenQualityWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenScoreGuardWork
public import SpectralRegularisation.Implementation.RootPhysicalReentrySpansWork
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

/-- All corrected matrix, basis, proxy and node arrays remain inside the
same passing frontier when the original batch score registers are guarded. -/
theorem guarded_frozen_spans {q R r s lambda qp F S query X W B:ℕ} (p:Parameters)
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (trial proxy:ℕ) (ht:trial≤140000) (hp:proxy≤140000) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    (D:SourceData p.n r s) (a:MachineState) (inp:NLALocalIterationCandidateData.Inputs p.n r s lambda qp F S query X W B a)
    (st:Stored D lambda qp F S X W a) (live:Live p.n r s lambda qp F S query X W B) (inj:Function.Injective D.eigenvals)
    (η:ℝ) (hη:0≤η) (hu:η≤1) (fine:∀ i,‖vectorWords p.n a.memory query i-D.μ i‖≤η*D.H⁻¹^(100*p.n))
    (trialData:rawMatrix a.memory (a.indices trial) p.n p.n=D.B)
    (trSpan:a.indices trial+2*p.n*p.n≤B) (prSpan:a.indices proxy+2*p.n*p.n≤B)
    {ticks:ℕ} {out:MachineState}
    (exec:execute (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) ticks {a with pc:=0}=some out)
    (halt:Halted (NLARootFrozenScoreGuard.guarded (advanceProgram sch trial proxy)) out):StoredSpans p.n out.indices:=by
  obtain ⟨v,b,eb,hb,_⟩:=advance sch adopt D a trial proxy ht hp inp st live inj η hη hu fine trialData trSpan prSpan
  have liveOut:=advance_spans sch adopt D a trial proxy ht hp inp st live inj η hη hu fine trialData trSpan prSpan eb hb
  obtain ⟨w,ew,hw,_,_,_,_,_,low⟩:=NLARootFrozenScoreGuard.guarded_run (advanceProgram sch trial proxy) a b v eb hb
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ exec ew halt hw).2
  rw [same]
  have endEq:=low 31 (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [endEq,low 120001 (by decide) (by decide) (by decide)];exact liveOut.current
  · rw [endEq,low 120002 (by decide) (by decide) (by decide)];exact liveOut.right
  · rw [endEq,low 120003 (by decide) (by decide) (by decide)];exact liveOut.inverse
  · rw [endEq,low 120004 (by decide) (by decide) (by decide)];exact liveOut.nodes
  · rw [endEq,low 118000 (by decide) (by decide) (by decide)];exact liveOut.proxy
end NLARootReferenceContinuation
end
