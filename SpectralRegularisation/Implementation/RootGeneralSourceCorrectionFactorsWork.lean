module

public import SpectralRegularisation.Implementation.RootGeneralSourceCorrectionWork
public import SpectralRegularisation.Implementation.RootGeneralCorrectionStoredFactorsWork

@[expose] public section

/-! The computed source correction keeps its two thin factors, in addition
to the full correction. The two addresses refer to the same halted run
whose eigensystem equations and operation count were already proved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData

theorem corrected_source_factors {q R n r s lambda Q F S query X W B : ℕ}
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (D : SourceData n r s)
    (a : MachineState) (pc : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*n))
    {ticks : ℕ} {f : MachineState} (ex : execute (sourceCorrectionProgram sch) ticks a=some f)
    (hf : Halted (sourceCorrectionProgram sch) f) :
    let Δ:=rawMatrix f.memory (bank f 53) n n
    Δ=rawMatrix f.memory (bank f 47) n r*rawMatrix f.memory (bank f 52) r n ∧ Δ.rank≤r := by
  obtain ⟨t,_,c,b,_,eb,hb,_,_,_,wb,ob,grow,_,lv,anchorSpan,_⟩:=
    source_w sch hq D a pc inputs stored live oldSimple η hη hη1 fine
  let g : Layout:=⟨n,r,lambda,query,Q,c.indices 125022,c.indices 31⟩
  let anchor:=outputEnd g
  let cg:=sourceCorrectionLayout g s F S X W anchor
  let b0:={b with pc:=0}
  have arg : CorrInputs cg b0:=
    ⟨wb.order,ob.rightRank,ob.leftRank,ob.x,ob.w,ob.q,ob.f,ob.leftFactor,ob.gen,wb.output,wb.endPtr⟩
  have back : g.front≤cg.base:=correction_front g anchor anchorSpan
  have bcap : B≤cg.base:=grow.trans back
  have spans : CorrLive cg:=⟨live.x.trans bcap,live.w.trans bcap,live.q.trans bcap,live.f.trans bcap,
    live.leftFactor.trans bcap,lv.gen.trans back,le_rfl⟩
  obtain ⟨v,e,ee,he,_,bke,_⟩:=compute_correction sch hq b0 rfl arg spans
  have both:=correction_stored_factors sch hq b0 rfl arg spans ee he
  let p:=sourceWProgram sch
  have run:=execute_sequence p (correctionProgram sch) a b e t v eb hb ee
  have halt:=halted_sequence p (correctionProgram sch) e he
  let last:=relocateState p.length e
  have same:=(execute_halted_trace_unique (sourceCorrectionProgram sch) a f last ticks _ ex run hf halt).2
  subst f
  have bk : CorrBook cg last:=bke.transfer (fun _ _=>rfl)
  dsimp only
  rw [bk.delta,bk.xq,bk.diff]
  exact both

end NLARootGeneralGenerator
end
