module

public import SpectralRegularisation.Implementation.RootTerminalLoopAdoptionWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPackingTariffWork
public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork
public import SpectralRegularisation.Implementation.RootTerminalUpdatedAdoptionSuffixWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSourceWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPackingWork
public import SpectralRegularisation.Implementation.RootGenericPackedAdoptionWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPackingSuffixWork
public import SpectralRegularisation.Implementation.RootTerminalActualRecurrentSourceWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPackedInputsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPencilNormPortsWork
public import SpectralRegularisation.Implementation.RootTerminalPackedInputsWork
public import SpectralRegularisation.Implementation.RootTerminalPhaseLevelWork
public import SpectralRegularisation.Implementation.RootTerminalCorrectedGainWork

@[expose] public section

/-! A charged terminal branch with normalized coordinate columns, both
physical matrix outputs and a certificate for rank-one resolvent adoption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLARootIndividualCoordinateCall NLARootIndividualReference NLAResolventTrueVectors NLARootOldPoleOneColumn
  NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator BigOperators

open NLARootRecurrentSelector NLARootInstalledArrayViews
open NLARootReferenceContinuation NLAFFTClientCauchyDenseCanonicalData

private theorem tariff_post_gain_pc {p : Parameters} {s : MachineState} {v : ℝ} (k : ℕ)
    (g : v≤potential p ⟨physicalB p.n s,physicalE p.n s⟩) :
    v≤potential p ⟨physicalB p.n {s with pc:=k},physicalE p.n {s with pc:=k}⟩:=g

theorem loop_adoption_tariff {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ} (adopt : NLARootGeneralGenerator.FastRetainedAdoption sch C) {p : Parameters} {A0 base trial proxy : CMatrix p.n} {stepIndex : ℕ}
    {installed s dir b : MachineState} {i : Fin p.n} {Ab : ℕ} {z c0 : ℂ}
    (seed : TerminalSeed p A0 base) (ledger : TerminalLedger p base stepIndex ⟨physicalB p.n installed,physicalE p.n installed⟩)
    (mat : Materialized p trial proxy installed) (spans : NLARootReferenceContinuation.StoredSpans p.n installed.indices)
    (norms : InstalledNorms p installed) (frame : Frame installed s) (d : Directions p.n s dir i)
    (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
      (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) Ab c0 z)
    (gain : potential p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩+1≤
      potential p (phasePoint p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
        (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) z))
    (avoid : ∀ j,¬(NLARootFirstIndividualPencil.B p.n dir+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir).charpoly.IsRoot (nodes p.n s j))
    (carry : NormalizationPorts p.n p.L dir b) (scalar : rawScalar b=(p.radius:ℂ)*z)
    (bs : b.indices 127205+2*(p.n*p.n)≤b.indices 31) (ending : b.indices 111013+2*(p.n*p.n)≤b.indices 31)
    (mb : readMatrix b.memory (b.indices 127205) p.n=NLARootFirstIndividualPencil.B p.n dir+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir)
    (me : readMatrix b.memory (b.indices 111013) p.n=physicalE p.n installed+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir)
    (raised : ∀ C : CMatrix p.n,frob C≤eta p →
      (9/10:ℝ)*‖(phasePoint p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
        (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) z).B.charpoly.discr‖≤
      ‖(corrected (phasePoint p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
        (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) z) C).B.charpoly.discr‖ →
      potential p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩+1≤
      potential p (corrected (phasePoint p ⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
        (NLARootFirstIndividualPencil.F p.n dir) (NLARootFirstIndividualPencil.F p.n dir) z) C)) :
    ∃ (k t u : ℕ) (packed final : MachineState),
      execute recurrentPackingSuffix k {b with pc:=0}=some packed ∧
      execute (updatedAdoptionSuffix sch) (k+1+(t+1+(10+1+u))) {b with pc:=0}=some final ∧ Halted (updatedAdoptionSuffix sch) final ∧
      k≤2*NLAVectorNormalizationProgram.clock p.n+96 ∧ (t:ℝ)≤rootCharge p.n p.L (b.indices 31+2*p.n+2*p.n+4) ∧
      (u:ℝ)≤29+(18*p.n*p.n:ℕ)+C*(NLARootGeneralGenerator.adoptionEnvelope p.n 1+NLARootGeneralGenerator.cofactorWeight p.n 1) ∧
      let F:=NLARootFirstIndividualPencil.F p.n dir
      let x : Point p.n:=⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
      let y:=phasePoint p x F F z
      Materialized p y.B y.E final ∧ StoredSpans p.n final.indices ∧ InstalledNorms p final ∧
      potential p x+1≤potential p ⟨physicalB p.n final,physicalE p.n final⟩ := by
  obtain ⟨k,packed,D,ek,hk,ck,dim,lvl,geo,hm,loc,den,inj,ts,ps,trial,db,pr,bend,one⟩:=
    loop_packing_tariff seed ledger mat spans norms frame d ph gain avoid carry scalar bs ending mb me
  have tr : packed.indices 127205+2*p.n*p.n≤packed.indices 31:=by simpa only [Nat.mul_assoc] using ts
  have er : packed.indices 111013+2*p.n*p.n≤packed.indices 31:=by simpa only [Nat.mul_assoc] using ps
  have tb : rawMatrix packed.memory (packed.indices 127205) p.n p.n=D.B:=by rw [NLARootInitialCandidateFrames.raw_square];exact trial.symm
  obtain ⟨t,u,last,el,hl,ct,cu,m,live,fit⟩:=packed_adoption_suffix sch hq adopt packed p D geo dim lvl den hm loc inj tr er tb
  rw [root_charge packed p.n p.L (b.indices 31+2*p.n+2*p.n+4) dim one lvl bend] at ct
  let F:=NLARootFirstIndividualPencil.F p.n dir
  let x : Point p.n:=⟨NLARootFirstIndividualPencil.B p.n dir,physicalE p.n installed⟩
  let y:=phasePoint p x F F z
  have matrix : D.B=y.B:=db
  have proxy : rawMatrix packed.memory (packed.indices 111013) p.n p.n=y.E:=by rw [NLARootInitialCandidateFrames.raw_square];exact pr
  rw [matrix,proxy] at m
  let step:=physicalB p.n last-y.B
  have cancel : y.B+step=physicalB p.n last:=by dsimp only [step];abel
  have retain : (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y step).B.charpoly.discr‖:=by
    change _≤‖(y.B+step).charpoly.discr‖;rw [cancel];exact m.retention
  have g : potential p x+1≤potential p (corrected y step):=raised step m.small retain
  change _≤potential p ⟨y.B+step,y.E⟩ at g
  rw [cancel,←m.error] at g
  let f:=relocateState recurrentPackingSuffix.length last
  have run:=execute_sequence _ _ _ _ _ _ _ ek hk el
  exact ⟨k,t,u,packed,f,ek,run,halted_sequence _ _ _ hl,ck,ct,cu,materialized_pc m _,live,
    individual_materialized_norms_pc fit _,tariff_post_gain_pc _ g⟩
#print axioms loop_adoption_tariff
end NLARootTerminalContinuation
end
