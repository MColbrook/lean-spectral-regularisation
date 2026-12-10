module

public import SpectralRegularisation.Implementation.RootIndividualMaterializedLiveWork
public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork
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
set_option maxRecDepth 1100
set_option maxHeartbeats 400000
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

def materializedStages {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [pairProgram sch,allocated,packCode,NLARootAdoptionRoot.rootProgram,NLANaturalIndexCode.program candidateSet,NLARootReferenceContinuation.advanceProgram sch 127205 111013]

def materializedSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=((materializedStages sch).map List.length).sum

def materializedProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) :=
  chainCode (materializedStages sch) 0 (materializedSize sch)++[.halt]

theorem materialized_end {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (s : MachineState) (atEnd : s.pc=materializedSize sch) :
    Halted (materializedProgram sch) s := by
  have h:=instruction_at_prefix (chainCode (materializedStages sch) 0 (materializedSize sch)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,materializedProgram,materializedSize,atEnd] using h

attribute [local irreducible] materializedSize NLARootReferenceContinuation.advanceProgram
  sourceCorrectionProgram pairProgram allocated NLARootIndividualCoordinateCall.packCode NLARootAdoptionRoot.rootProgram

theorem materialized_pc {p : Parameters} {T E : CMatrix p.n} {s : MachineState}
    (m : Materialized p T E s) (k : ℕ) : Materialized p T E {s with pc:=k} :=
  ⟨m.dimension,m.frontier,m.error,m.left_inverse,m.right_inverse,m.diagonalization,m.injective,
    m.simple,m.rank,m.small,m.retention⟩

theorem relocated_gain {p : Parameters} {s : MachineState} {v : ℝ} (k : ℕ)
    (h : v ≤ potential p ⟨physicalB p.n s,physicalE p.n s⟩) :
    v ≤ potential p ⟨physicalB p.n {s with pc:=k},physicalE p.n {s with pc:=k}⟩ := h

theorem materialize_live_from_phase {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ}
    (ready : FastRetainedAdoption sch C) {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    let B:=NLARootFirstIndividualPencil.B p.n ini
    let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini
    ∃ (total : ℕ) (out : MachineState),execute (materializedProgram sch) total {a with pc:=0}=some out ∧
      Halted (materializedProgram sch) out ∧
      (total:ℝ)≤124+(18*p.n*p.n:ℕ)+(2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2:ℕ)+
        (2*NLAVectorNormalizationProgram.clock p.n:ℕ)+rootCharge p.n p.L (packedFrontier q R p.n (dirs.indices 31))+
        C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧ Materialized p (B+E) E out ∧ NLARootReferenceContinuation.StoredSpans p.n out.indices ∧
      potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dirs i:ℝ))/100 ≤
        potential p ⟨physicalB p.n out,physicalE p.n out⟩ := by
  intro B E
  obtain ⟨u,v,b,f,D,eu,hu,ev,hv,cu,cv,cl,_,dx,dw,dl,dq,ds,df,dh,db⟩:=normalized_source sch hq h normA
  obtain ⟨dim,level,geo,eB⟩:=packed_geometry sch hq h eu hu cl normA
  have mat : HEq (NLALocalIterationImplicitReference.currentMatrix (packed f)) D.B:=by rw [db];exact eB
  have loc:=packed_located sch hq h eu hu cl D dx dw dl dq ds df
  have old : Function.Injective D.eigenvals:=dl ▸ h.prior.prior.direction.reference.injective
  obtain ⟨tr,pr,tb,eb⟩:=packed_update sch hq h eu hu cl
  obtain ⟨w,k,rt,last,ew,hw,ek,hk,cw,ck,M,live⟩:=
    materialized_matched_live sch ready (packed f) p D geo dim level dh mat loc old tr pr (tb.trans db.symm)
  rw [eb,db] at M
  obtain ⟨ep,hp⟩:=pack_exec f
  obtain ⟨ec,hc,_⟩:=candidate_exec rt
  let total:=u+1+(v+1+(23+1+(w+1+(10+1+(k+1+0)))))
  have trace : ChainExecution (materializedStages sch) {a with pc:=0} total last :=
    .cons _ _ _ b last u _ eu hu (.cons _ _ b f last v _ ev hv (.cons _ _ f (packed f) last 23 _ ep hp
      (.cons _ _ (packed f) rt last w _ ew hw (.cons _ _ rt (candidateReady rt) last 10 _ ec hc
      (.cons _ [] (candidateReady rt) last last k 0 ek hk (.nil last))))))
  have run:=NLARootChargedChainEndpoint.chain_executes (materializedStages sch) (materializedSize sch) (by simp [materializedStages])
    {a with pc:=0} last total rfl (by exact trace)
  let out:={last with pc:=materializedSize sch}
  let Δ:=physicalB p.n last-(B+E)
  have update : B+E+Δ=physicalB p.n last:=by dsimp only [Δ];abel
  have retention := M.retention
  have gain:=retained_corrected_phase_gain h Δ M.small (by
    change (9/10:ℝ)*‖(B+E).charpoly.discr‖≤‖(B+E+Δ).charpoly.discr‖
    rw [update];exact retention)
  have gain' : potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dirs i:ℝ))/100 ≤
      potential p ⟨B+E+Δ,E⟩:=by
    simpa only [B,E,NLARootFirstIndividualPencil.B,NLARootFirstIndividualPhase.point,phasePoint,corrected,zero_add] using gain
  have errorWord : physicalE p.n last=E:=M.error
  rw [update] at gain'
  have finalGain : potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dirs i:ℝ))/100 ≤
      potential p ⟨physicalB p.n last,physicalE p.n last⟩:=by
    rw [errorWord]
    exact gain' 
  have cost:=root_charge (packed f) p.n p.L _ dim (packed_words f).2.1 level (exact_packed_frontier sch hq h eu hu cl)
  rw [cost] at cw
  refine ⟨total,out,run,materialized_end sch out rfl,?_,?_,live,?_⟩
  · have uu:=(Nat.cast_le (α:=ℝ)).2 cu
    have vv:=(Nat.cast_le (α:=ℝ)).2 cv
    dsimp only [total]
    push_cast at uu vv ck ⊢
    linarith only [uu,vv,cw,ck]
  · change Materialized p (B+E) E {last with pc:=materializedSize sch}
    exact materialized_pc M _
  · exact relocated_gain (materializedSize sch) finalGain

end NLARootIndividualReference
end
