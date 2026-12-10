module

public import SpectralRegularisation.Implementation.RootGeneralCorrectionExecutionWork
public import SpectralRegularisation.Implementation.RootGeneralSourceWWork

@[expose] public section

/-! The same deterministic execution returns a corrected diagonalisation
from the original stored source and its accurate matched queries. The
correction, basis and inverse are all read from physical output arrays. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLABalancedRecoveryStageSequence
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy
open scoped Matrix.Norms.L2Operator

def sourceCorrectionLayout (g : Layout) (v f s oldX oldW anchor : ℕ) : CorrLayout :=
  ⟨g.n,g.r,v,oldX,oldW,g.qptr,f,s,g.gen,wAddr g anchor,wEnd g anchor⟩
def sourceCorrectionProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  sequenceProgram (sourceWProgram sch) (correctionProgram sch)

theorem correction_front (g : Layout) (anchor : ℕ) (ha : g.endPtr≤anchor) : g.front≤wEnd g anchor := by
  have a : g.front≤g.endPtr := by
    dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates,Layout.cauchy,Layout.spare,Layout.identity,
      Layout.negative,Layout.ones,Layout.right]
    omega
  apply (a.trans ha).trans
  dsimp [wEnd,wAddr,gvAddr,recoveryEnd,coordinateInverseAddr,leftProductAddr,firstTransposeAddr,ukAddr]
  omega

theorem corrected_source {q R n r s lambda Q F S query X W B : ℕ}
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (D : SourceData n r s)
    (a : MachineState) (pc : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    let z:=vectorWords n a.memory query
    ∃ (ticks u : ℕ) (c f : MachineState) (C : Choices D z),
      execute (sourceCorrectionProgram sch) ticks a=some f ∧ Halted (sourceCorrectionProgram sch) f ∧
      execute (NLARootGeneralCandidate.program sch) u a=some c ∧ ScaledState C c ∧
      let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
      let anchor:=outputEnd g
      let cg:=sourceCorrectionLayout g s F S X W anchor
      let Xp:=rawMatrix f.memory (f.indices 129011) n n
      let Wp:=rawMatrix f.memory (bank f 45) n n
      let Δ:=rawMatrix f.memory (bank f 53) n n
      ticks ≤ sourceInverseClock q R n r s S query B g+14+recoveryClock q R n anchor+originalWClock q R g anchor+
        1+correctionClock q R cg ∧
      CorrBook cg f ∧ OriginalBank n r s lambda Q F S query X W B (c.indices 91088) (c.indices 125022) f ∧
      Prefix B a f ∧ B≤cg.base ∧ c.indices 91088+2*n*n≤cg.base ∧
      Wp*Xp=1 ∧ Xp*Wp=1 ∧ ‖Wp‖ ≤ 2*D.H^(32*n) ∧ Δ=(Xp*diagonal z-D.B*Xp)*Wp ∧
      Real.sqrt (frobeniusSquared Δ) ≤ η ∧ D.B+Δ=Xp*diagonal z*Wp ∧ (D.B+Δ)*Xp=Xp*diagonal z := by
  let z:=vectorWords n a.memory query
  obtain ⟨t,u,c,b,C,eb,hb,ec,good,tc,wb,ob,grow,basisSpan,lv,anchorSpan,_,mb,storedB,words,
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
  have dd : rawMatrix f.memory (bank f 53) n n=(D.X₀*D.Q)*
      (rawMatrix c.memory (c.indices 125022) r n*rawMatrix b0.memory cg.wptr n n-D.F*(D.Sᴴ*D.W₀)) := by
    rw [bk.delta];exact val
  refine ⟨_,u,c,f,C,ex,halted_sequence _ _ _ he,ec,good,?_,bk,ofi,?_,bcap,xcap,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_right tc 1) cv
  · intro x hx
    exact (me x (hx.trans_le bcap)).trans (mb x hx)
  · rw [xb,ww,dd]
    exact ⟨ib,ib',norm,delta,small,eq1,eq2⟩

end NLARootGeneralGenerator
end
