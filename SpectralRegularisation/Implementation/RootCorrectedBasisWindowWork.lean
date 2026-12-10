module

public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionWork
public import SpectralRegularisation.Implementation.RootGeneralSourceWWork

@[expose] public section

/-! Read back the normalized columns and inverse bound from the general executable reference correction. The source trace and prefix transport are reused from RootGeneralSourceCorrectionWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLABalancedRecoveryStageSequence
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy
open NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

theorem correction_scaled_basis {q R n r s lambda Q F S query X W B : ℕ}
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (D : SourceData n r s)
    (a : MachineState) (pc : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    ∃ (ticks : ℕ) (f : MachineState),execute (sourceCorrectionProgram sch) ticks a=some f ∧ Halted (sourceCorrectionProgram sch) f ∧
      (∀ j : Fin n,(8/9:ℝ)≤‖columnMatrix (rawMatrix f.memory (f.indices 129011) n n) j‖ ∧
        ‖columnMatrix (rawMatrix f.memory (f.indices 129011) n n) j‖≤1) ∧ ‖rawMatrix f.memory (bank f 45) n n‖≤2*D.H^(32*n) := by
  let z:=vectorWords n a.memory query
  obtain ⟨t,u,c,b,C,eb,hb,ec,good,tc,wb,ob,grow,basisSpan,lv,anchorSpan,cb,mb,storedB,words,
    _,_,_,_,ib,ib',norm,delta,small,eq1,eq2⟩:=source_w sch hq D a pc inputs stored live oldSimple η hη hη1 fine
  let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
  let anchor:=outputEnd g
  let cg:=sourceCorrectionLayout g s F S X W anchor
  let b0:={b with pc:=0}
  have arg : CorrInputs cg b0:=
    ⟨wb.order,ob.rightRank,ob.leftRank,ob.x,ob.w,ob.q,ob.f,ob.leftFactor,ob.gen,wb.output,wb.endPtr⟩
  have back : g.front≤cg.base:=correction_front g anchor anchorSpan
  have bcap : B≤cg.base:=grow.trans back
  have xcap : c.indices 91088+2*n*n≤cg.base:=basisSpan.trans back
  have spans : CorrLive cg:=⟨live.x.trans bcap,live.w.trans bcap,live.q.trans bcap,live.f.trans bcap,
    live.leftFactor.trans bcap,lv.gen.trans back,le_rfl⟩
  obtain ⟨v,e,ee,he,cv,bke,me,ie,_,val⟩:=compute_correction sch hq b0 rfl arg spans
  let p:=sourceWProgram sch
  let f:=relocateState p.length e
  have ex:=execute_sequence p (correctionProgram sch) a b e t v eb hb ee
  have bk : CorrBook cg f:=bke.transfer (fun _ _=>rfl)
  have ofi : OriginalBank n r s lambda Q F S query X W B (c.indices 91088) (c.indices 125022) f :=
    ob.transfer (fun i hi=>ie i (by omega))
  have oldx : rawMatrix b0.memory cg.oldX n n=D.X₀:=storedB.x
  have oldq : rawMatrix b0.memory cg.qptr n r=D.Q:=storedB.q
  have oldg : rawMatrix b0.memory cg.gen r n=rawMatrix c.memory (c.indices 125022) r n:=words.generator
  have oldf : rawMatrix b0.memory cg.fptr r s=D.F:=storedB.f
  have olds : rawMatrix b0.memory cg.sptr n s=D.S:=storedB.leftFactor
  have oldw : rawMatrix b0.memory cg.oldW n n=D.W₀:=storedB.w
  change rawMatrix e.memory cg.delta n n=(rawMatrix b0.memory cg.oldX n n*rawMatrix b0.memory cg.qptr n r)*
    (rawMatrix b0.memory cg.gen r n*rawMatrix b0.memory cg.wptr n n-rawMatrix b0.memory cg.fptr r s*
      ((rawMatrix b0.memory cg.sptr n s)ᴴ*rawMatrix b0.memory cg.oldW n n)) at val
  rw [oldx,oldq,oldg,oldf,olds,oldw] at val
  have xb : rawMatrix f.memory (f.indices 129011) n n=rawMatrix b.memory (c.indices 91088) n n := by
    rw [ofi.basis]
    exact rawMatrix_prefix _ _ _ _ b0 f me xcap
  have ww : rawMatrix f.memory (bank f 45) n n=rawMatrix b0.memory cg.wptr n n := by
    rw [bk.w]
    exact rawMatrix_prefix _ _ _ _ b0 f me spans.w
  have columns : rawMatrix f.memory (f.indices 129011) n n=candidateBasis C :=
    xb.trans ((rawMatrix_prefix _ _ _ _ c b cb basisSpan).trans ((NLARootInitialCandidateFrames.raw_square _ _ _).trans good.basis))
  refine ⟨_,f,ex,halted_sequence _ _ _ he,?_,?_⟩
  · intro j
    rw [columns]
    have fine' : ‖z j-D.μ j‖≤D.H⁻¹^(60*n):=(fine j).trans (source_radius_100_le_60 D η hη hη1)
    have cap:=scaled_column_norms C j fine'
    exact ⟨cap.1,cap.2.1⟩
  · rw [ww];exact norm
end NLARootGeneralGenerator
end
