module

public import SpectralRegularisation.Implementation.RootIndividualPhaseToLiveWork
public import SpectralRegularisation.Implementation.RootMatchedReferenceBasisWindowWork
public import SpectralRegularisation.Implementation.RootTerminalFixedEnergyWindowWork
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

attribute [local irreducible] materializedSize NLARootReferenceContinuation.advanceProgram
  sourceCorrectionProgram pairProgram allocated NLARootIndividualCoordinateCall.packCode NLARootAdoptionRoot.rootProgram

open NLARootTerminalContinuation

theorem individual_materialized_norms_pc {p : Parameters} {a : MachineState} (fit : InstalledNorms p a) (k : ℕ) : InstalledNorms p {a with pc:=k} := ⟨fit.columns,fit.inverse⟩

theorem materialize_norms_from_phase {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ}
    (ready : FastRetainedAdoption sch C) {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    ∃ (total : ℕ) (out : MachineState),execute (materializedProgram sch) total {a with pc:=0}=some out ∧
      Halted (materializedProgram sch) out ∧ InstalledNorms p out := by
  obtain ⟨u,v,b,f,D,eu,hu,ev,hv,cu,cv,cl,_,dx,dw,dl,dq,ds,df,dh,db⟩:=normalized_source sch hq h normA
  obtain ⟨dim,level,geo,eB⟩:=packed_geometry sch hq h eu hu cl normA
  have mat : HEq (NLALocalIterationImplicitReference.currentMatrix (packed f)) D.B:=by rw [db];exact eB
  have loc:=packed_located sch hq h eu hu cl D dx dw dl dq ds df
  have old : Function.Injective D.eigenvals:=dl ▸ h.prior.prior.direction.reference.injective
  obtain ⟨tr,pr,tb,eb⟩:=packed_update sch hq h eu hu cl
  obtain ⟨w,k,rt,last,ew,hw,ek,hk,cols,winv⟩:=
    materialized_matched_basis sch hq ready (packed f) p D geo dim level dh mat loc old tr pr (tb.trans db.symm)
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
  exact ⟨total,out,run,materialized_end sch out rfl,
    individual_materialized_norms_pc (show InstalledNorms p last from ⟨cols,winv⟩) _⟩
end NLARootIndividualReference
end
