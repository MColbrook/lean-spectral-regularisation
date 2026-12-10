module

public import SpectralRegularisation.Implementation.RootIndividualRoundPhaseWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCorrectionWork
public import SpectralRegularisation.Implementation.RootIndividualRoundTrialBudgetWork
public import SpectralRegularisation.Implementation.RootSecondIndividualCorrectionWork
public import SpectralRegularisation.Implementation.RootSecondCorrectionBootstrapWork
public import SpectralRegularisation.Implementation.RootRepeatedCoordinatePhaseLevelWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalWeightsWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallEndpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLABalancedRecoveryStageSequence NLARootSelectorParameters
  NLAMatrixMemoryRefinement NLARootRecurrentSelector
open NLARootTerminalContinuation NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

def roundCorrected {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (roundPhase be) (secondCorrection sch)

def roundCapture {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (roundPhase be) (sequenceProgram (NLARootFirstIndividualUpdate.pairProgram sch)
    (sequenceProgram NLARootIndividualCoordinateCall.allocated NLARootIndividualCoordinateCall.packCode))

/-- Execute an arbitrary accelerated individual correction, recover its physical
root-preparation state, and advance the iteration and error bounds. -/
theorem round_corrected_from_scan {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {b r f : MachineState} {round v : ℕ}
    (h : RoundObservation p A base round b r f) (next : f.indices 114016=1)
    (acc : accelerated p) (level : b.indices 91010=p.L)
    (radius : b.registers 106180=p.radius) (delta : b.registers 90000=p.delta)
    (ef : execute secondSelector v {b with pc:=0}=some f)
    (hf : Halted secondSelector f) :
    ∃ (d j t w a c root adoptTime Ab Ad : ℕ) (ready last : MachineState),
      let prefixTime:=5+1+(v+1+d)+1+4+1+j+1+t+1+w
      let tail:=a+1+(c+1+(23+1+(root+1+(10+1+adoptTime))))
      let B:=physicalB p.n last
      let E:=physicalE p.n last
      let X:=physicalX p.n last
      let W:=physicalW p.n last
      let l:=physicalValues p.n last
      execute (roundCorrected sch be) (prefixTime+1+tail) {b with pc:=0}=some last ∧
      Halted (roundCorrected sch be) last ∧ last.indices 0=p.n ∧ StoredSpans p.n last.indices ∧
      W*X=1 ∧ X*W=1 ∧ B=X*diagonal l*W ∧ Function.Injective l ∧ B.charpoly.Separable ∧
      frob E<p.delta/(2:ℝ)^10 ∧ ‖B-A‖<p.delta/3 ∧ ‖B‖<2 ∧ G0 p<‖B.charpoly.discr‖ ∧
      TerminalLedger p base (round+1) ⟨B,E⟩ ∧ round+1<T p ∧ InstalledNorms p last ∧
      (∃ trial proxy : CMatrix p.n, Materialized p trial proxy last) ∧
      potential p ⟨physicalB p.n b,physicalE p.n b⟩+(∑ i : Fin p.n,f.memory (f.indices 114012+i.val))/100≤potential p ⟨B,E⟩ ∧
      d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧ t≤NLARootFirstIndividualPencil.clock p.n ∧
      (w:ℝ)≤NLARootFirstIndividualPhase.clock be p.n Ab Ad ∧ a≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      c≤27+2*NLAVectorNormalizationProgram.clock p.n ∧
      execute (roundCapture sch be) (prefixTime+1+(a+1+(c+1+23))) {b with pc:=0}=some ready ∧
      (root:ℝ)≤NLARootAdoptionRoot.timeBudget {ready with pc:=0} ∧
      (adoptTime:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(NLARootGeneralGenerator.adoptionEnvelope p.n 1+NLARootGeneralGenerator.cofactorWeight p.n 1) :=by
  obtain ⟨d,j,t,w,k,Ab,Ad,g,_,phase,y,_,ew,hw,res,wt,fr,sc,lev,cs,cy,chosen,cd,cj,ct,cw⟩:=
    round_coordinate_phase_level be h level radius delta ef hf
  obtain ⟨a,c,root,ar,ready,last,ec,hc,m,live,fit,gain,ca,cc,capTrace,cr,ca'⟩:=round_corrected_reference sch hq adopt
    h next acc h.frame res wt h.seed.input_bound h.normalized lev fr cs cy sc chosen
  obtain ⟨ledger,iterations,budget,distance,cap,disc,simple⟩:=
    round_corrected_ledger h next acc res wt chosen m gain
  have words : (∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i.val:ℝ))=
      ∑ i : Fin p.n,f.memory (f.indices 114012+i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h.result.cache.stable.weight_pointer]
    exact (h.result.cache.words i.val (by rw [h.scan_dimension]; exact i.isLt)).symm
  rw [words] at gain
  exact ⟨d,j,t,w,a,c,root,ar,Ab,Ad,relocateState (roundPhase be).length ready,relocateState (roundPhase be).length last,
    execute_sequence _ _ _ _ _ _ _ ew hw ec,halted_sequence _ _ _ hc,m.dimension,live,m.left_inverse,m.right_inverse,
    m.diagonalization,m.injective,simple,budget,distance,cap,disc,ledger,iterations,individual_materialized_norms_pc fit _,⟨_,_,materialized_pc m _⟩,gain,cd,cj,ct,cw,ca,cc,execute_sequence _ _ _ _ _ _ _ ew hw capTrace,cr,ca'⟩
end NLARootIndividualReference
end
