module

public import SpectralRegularisation.Implementation.RootSecondIndividualCorrectionWork
public import SpectralRegularisation.Implementation.RootIndividualRoundNormalizedSourceWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPriorWordsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCorrectedGainWork
public import SpectralRegularisation.Implementation.RootNormalizedSecondCoordinateSourceWork
public import SpectralRegularisation.Implementation.RootRepeatedPackedPriorWork
public import SpectralRegularisation.Implementation.RootRepeatedPackedGeometryWork
public import SpectralRegularisation.Implementation.RootRepeatedPackedLocatedWork
public import SpectralRegularisation.Implementation.RootRepeatedPackedMatricesWork
public import SpectralRegularisation.Implementation.RootGenericPackedAdoptionWork
public import SpectralRegularisation.Implementation.RootRepeatedCorrectedGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open Polynomial NLAResolventTrueVectors NLARootFirstIndividualUpdate NLARootOldPoleOneColumn
open NLARootIndividualCoordinateCall NLAMatrixMemoryRefinement NLARootRecurrentPhase NLARootReferenceContinuation
open NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLAFFTClientBatchedCoreArbitraryLogScale NLARootGeneralGenerator NLARootTerminalContinuation NLABalancedRecoveryStageSequence NLARootGeneralInverse NLAFFTClientCauchyWholeLogClock NLALocalIterationImplicitReference
open scoped Matrix.Norms.L2Operator BigOperators

/-- second_corrected_reference for the reference retained at an arbitrary iteration. -/
theorem round_corrected_reference {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ} (adopt : FastRetainedAdoption sch C) {p : Parameters} {A base : CMatrix p.n} {b r f g phase : MachineState}
    {round : ℕ} {y : ℂ} {k Ab : ℕ}
    (h : RoundObservation p A base round b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (normA : ‖A‖≤1)
    (norms : NLARootTerminalContinuation.InstalledNorms p b)
    (lev : phase.indices 91010=p.L) (fr : UpdateFrame p.n g phase) (cs : phase.indices 126020+2*p.n≤phase.indices 31)
    (cy : readVector p.n phase.memory (phase.indices 126020)=(fun i=>star (readVector p.n g.memory (g.indices 110013) i)))
    (scalar : (⟨phase.registers 127040,phase.registers 127041⟩:ℂ)=(p.radius:ℂ)*y) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let trial:=phasePoint p x F F y
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    ∃ (a c t u : ℕ) (ready last : MachineState),
      execute (secondCorrection sch) (a+1+(c+1+(23+1+(t+1+(10+1+u))))) {phase with pc:=0}=some last ∧
      Halted (secondCorrection sch) last ∧ Materialized p trial.B trial.E last ∧ StoredSpans p.n last.indices ∧
      InstalledNorms p last ∧
      potential p x+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100≤
        potential p ⟨physicalB p.n last,physicalE p.n last⟩ ∧
      a≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      c≤27+2*NLAVectorNormalizationProgram.clock p.n ∧
      execute (sequenceProgram (NLARootFirstIndividualUpdate.pairProgram sch) (sequenceProgram allocated packCode))
        (a+1+(c+1+23)) {phase with pc:=0}=some ready ∧
      (t:ℝ)≤NLARootAdoptionRoot.timeBudget {ready with pc:=0} ∧
      (u:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) :=by
  intro F x trial chosen
  obtain ⟨a,c,tr,final,D,ex,hx,ec,hc,ca,cc,cl,Dword,Dnodes,DX,DW,DQ,DS,DF,raw,dh,de,me,back,s1,s2,mem,ix⟩:=
    round_normalized_source sch hq h flag acc frame res wt normA norms fr cs cy scalar chosen
  have grow : phase.indices 31≤tr.indices 31:=by omega
  have prior:=packed_prior_words (round_direction_prior_words h frame res wt) fr cl grow mem ix
  let ref:=roundPencil h g
  let row:=readVector p.n g.memory (g.indices 110015)
  let Z:=(p.radius:ℂ)*y
  have ident : trial.B=ref.B+Z • rowOuter ref.u row:=rfl
  have cap : ‖ref.B+Z • rowOuter ref.u row‖≤2:=by rw [←ident,←de];exact D.matrixNorm
  have oldnorm:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ h.left_inverse
    h.diagonalization h.ledger.norm
  obtain ⟨dim,pl,geo,mat⟩:=repeated_packed_geometry prior cl lev (ix _ (by decide) (by decide) (by decide)) raw cap oldnorm
  have mat' : HEq (currentMatrix (packed final)) D.B:=by rw [de,ident];exact mat
  have loc:=repeated_packed_located prior cl D DX DW Dnodes DQ DS DF
  have inj : Function.Injective D.eigenvals:=Dnodes ▸ h.injective
  obtain ⟨ts,ps,mb,proxy⟩:=packed_updated_pair cl s1 s2 Dword.symm me
  obtain ⟨t,u,last,ea,ha,ct,cu,m,live,fit⟩:=packed_adoption_suffix sch hq adopt (packed final) p D geo dim pl dh mat' loc inj ts ps mb
  rw [proxy,de] at m
  have gain:=round_materialized_gain h flag acc frame res wt chosen m
  obtain ⟨ep,hp⟩:=pack_exec final
  have join1:=execute_sequence _ _ _ _ _ _ _ ep hp ea
  have halt1:=halted_sequence packCode _ _ ha
  have join2:=execute_sequence _ _ _ _ _ _ _ ec hc join1
  have halt2:=halted_sequence allocated _ _ halt1
  have join3:=execute_sequence _ _ _ _ _ _ _ ex hx join2
  have halt3:=halted_sequence (NLARootFirstIndividualUpdate.pairProgram sch) _ _ halt2
  have capture:=execute_sequence _ _ _ _ _ _ _ ex hx (execute_sequence _ _ _ _ _ _ _ ec hc ep)
  refine ⟨a,c,t,u,_,_,join3,halt3,materialized_pc m _,live,individual_materialized_norms_pc fit _,?_,ca,cc,capture,ct,cu⟩
  exact relocated_gain _ gain
end NLARootIndividualReference
end
