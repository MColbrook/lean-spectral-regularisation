module

public import SpectralRegularisation.Implementation.RootIndividualCorrectionLayoutWork
public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork
public import SpectralRegularisation.Implementation.RootIndividualCorrectedPhaseGainWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! A fixed complete reference change after the first individual phase.
The output basis, inverse, and correction belong to the same halted run.
The retained gain is compared to the pre-update selector's own weights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLAMatrixMemoryRefinement NLARootIndividualCoordinateCall
  NLARootOldPoleOneColumn NLAResolventTrueVectors NLAUniformMatrixScheduler NLARootGeneralGenerator
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLARootGeneralInverse
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAFFTClientBatchedCoreArbitraryLogScale
open scoped BigOperators Matrix.Norms.L2Operator

def correctionStages {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [pairProgram sch,allocated,packCode,NLARootAdoptionRoot.rootProgram,NLANaturalIndexCode.program candidateSet,sourceCorrectionProgram sch]

def correctionSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=((correctionStages sch).map List.length).sum

def afterPhaseProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  chainCode (correctionStages sch) 0 (correctionSize sch)++[.halt]

theorem corrected_end {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (s : MachineState) (atEnd : s.pc=correctionSize sch) :
    Halted (afterPhaseProgram sch) s := by
  have h:=instruction_at_prefix (chainCode (correctionStages sch) 0 (correctionSize sch)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,afterPhaseProgram,correctionSize,atEnd] using h

theorem after_phase {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ}
    (ready : FastRetainedAdoption sch C) {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    ∃ (total : ℕ) (packedInput roots out : MachineState),
      execute (afterPhaseProgram sch) total {a with pc:=0}=some out ∧ Halted (afterPhaseProgram sch) out ∧
      (total:ℝ)≤95+(2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2:ℕ)+
        (2*NLAVectorNormalizationProgram.clock p.n:ℕ)+NLARootAdoptionRoot.timeBudget {packedInput with pc:=0}+
          C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧
      packedInput.indices 0=p.n ∧ packedInput.indices 1=1 ∧ packedInput.indices 91010=p.L ∧
      let Z:=(p.radius:ℂ)*z
      let B:=NLARootFirstIndividualPencil.B p.n ini
      let E:=Z • NLARootFirstIndividualPencil.F p.n ini
      let val:=vectorWords p.n out.memory (out.indices 129007)
      let X:=rawMatrix out.memory (out.indices 129011) p.n p.n
      let W:=rawMatrix out.memory (bank out 45) p.n p.n
      let Δ:=rawMatrix out.memory (bank out 53) p.n p.n
      out.indices 129000=p.n ∧ out.indices 129007=roots.indices 96081 ∧
      Δ=rawMatrix out.memory (bank out 47) p.n 1*rawMatrix out.memory (bank out 52) 1 p.n ∧
      W*X=1 ∧ X*W=1 ∧ B+E+Δ=X*diagonal val*W ∧ frob Δ≤eta p ∧ Δ.rank≤1 ∧
        Function.Injective val ∧ (B+E+Δ).charpoly.Separable ∧
        potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dirs i:ℝ))/100≤potential p ⟨B+E+Δ,E⟩ := by
  obtain ⟨u,v,b,f,D,eu,hu,ev,hv,cu,cv,cl,_,dx,dw,dl,dq,ds,df,dh,db⟩:=normalized_source sch hq h normA
  obtain ⟨dim,level,geo,eB⟩:=packed_geometry sch hq h eu hu cl normA
  have mat : HEq (NLALocalIterationImplicitReference.currentMatrix (packed f)) D.B:=by rw [db];exact eB
  have loc:=packed_located sch hq h eu hu cl D dx dw dl dq ds df
  have old : Function.Injective D.eigenvals:=dl ▸ h.prior.prior.direction.reference.injective
  obtain ⟨w,k,rt,last,ew,hw,ek,hk,cw,ck,mem,orderOut,queryOut,_,_,_,_,_,factors,wx,xw,diag,frob,rank,ret,inj,simple,_⟩:=
    corrected_matched_layout sch ready (packed f) p D geo dim level dh mat loc old
  obtain ⟨ep,hp⟩:=pack_exec f
  obtain ⟨ec,hc,_⟩:=candidate_exec rt
  let total:=u+1+(v+1+(23+1+(w+1+(10+1+(k+1+0)))))
  have trace : ChainExecution (correctionStages sch) {a with pc:=0} total last :=
    .cons _ _ _ b last u _ eu hu (.cons _ _ b f last v _ ev hv (.cons _ _ f (packed f) last 23 _ ep hp
      (.cons _ _ (packed f) rt last w _ ew hw (.cons _ _ rt (candidateReady rt) last 10 _ ec hc
      (.cons _ [] (candidateReady rt) last last k 0 ek hk (.nil last))))))
  have run:=NLARootChargedChainEndpoint.chain_executes (correctionStages sch) (correctionSize sch) (by simp [correctionStages])
    {a with pc:=0} last total rfl (by exact trace)
  let out:={last with pc:=correctionSize sch}
  let Δ:=rawMatrix last.memory (bank last 53) p.n p.n
  have retained:=retained_corrected_phase_gain h Δ frob (by
    change (9/10:ℝ)*‖(NLARootFirstIndividualPencil.B p.n ini+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini).charpoly.discr‖≤
      ‖((NLARootFirstIndividualPencil.B p.n ini+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini)+Δ).charpoly.discr‖
    rw [←db];exact ret)
  have uu:=(Nat.cast_le (α:=ℝ)).2 cu
  have vv:=(Nat.cast_le (α:=ℝ)).2 cv
  rw [db] at diag simple
  have span : rt.indices 96081+2*p.n ≤ rt.indices 31 := by
    obtain ⟨w',r',D',ee,hh,_,result,_,_⟩:=matched_source_at_dimension (packed f) p D geo dim rfl level dh mat
    have ri:=(execute_halted_trace_unique _ _ _ _ _ _ ee ew hh hw).2
    subst r'
    rw [result.frontier]
    have od : NLALocalIterationImplicitReference.order (NLARootAdoptionPrecisionProgram.prepared {(packed f) with pc:=0})=p.n :=
      (NLARootAdoptionRootFrames.prepared_index _ 0 (by decide) (by decide)).trans dim
    rw [od]
  have vals:=NLAFFTClientStoredCandidateMatrixPrefix.nodeVector_prefix (rt.indices 31) (rt.indices 96081) p.n rt last mem span
  change vectorWords p.n last.memory (rt.indices 96081)=vectorWords p.n rt.memory (rt.indices 96081) at vals
  refine ⟨total,packed f,rt,out,run,corrected_end sch out rfl,?_,?_⟩
  · dsimp only [total]
    push_cast at uu vv ⊢
    linarith only [uu,vv,cw,ck]
  · refine ⟨dim,(packed_words f).2.1,level,?_⟩
    dsimp only [out,bank] at wx xw diag frob rank simple inj factors ⊢
    rw [queryOut,vals]
    refine ⟨orderOut,rfl,factors,wx,xw,diag,frob,rank,inj,simple,?_⟩
    simpa only [NLARootFirstIndividualPencil.B, NLARootFirstIndividualPhase.point,phasePoint,corrected,zero_add,Δ,bank] using retained

end NLARootIndividualReference
end
