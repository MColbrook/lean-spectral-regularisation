module

public import SpectralRegularisation.Implementation.RootAssemblyCurrentNumeratorProducerWork
public import SpectralRegularisation.Implementation.RootAssemblySavedStarterFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyRescanSavedReferenceWork
public import SpectralRegularisation.Implementation.RootAssemblySavedRescanDepthWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCheckpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootOldPoleInitialRuntime NLARootOldPoleOneColumn NLAMatrixMemoryRefinement
  NLAResolventTrueVectors NLARootOldPoleFrobenius NLARootBatch.ReferenceTransport
  NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootRecurrentSelector

def currentSourceSelection {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R):Program:=
  sequenceProgram (currentNumerators sch) secondSelector

def starterSelectionCost (q R n L:ℕ):ℕ:=(NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2+23+
  1000*(n+1)^2+1000*((n+1)^2+(n+1)*(2048*n*L+3))

theorem execute_source_selection {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s:MachineState}
    (cp:IndividualCheckpoint p A base j s) (flag:s.indices 114016=2):
    ∃ (t v G:ℕ) (a ready raw out:MachineState) (D:SourceData p.n 1 1),
      execute (currentSourceSelection sch) t {s with pc:=0}=some out ∧ Halted (currentSourceSelection sch) out ∧
      {out with pc:=0}= {raw with pc:=0} ∧ t≤starterSelectionCost q R p.n p.L ∧
      execute secondSelector v {a with pc:=0}=some raw ∧ Halted secondSelector raw ∧
      RoundObservation p A base j a ready raw ∧ RoundControls p a ∧ raw.indices 114016=2 ∧
      NumeratorInputs D G a ∧ G=a.indices 31 ∧ D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧
      D.eigenvals=physicalValues p.n a ∧ D.B=readMatrix a.memory (a.indices 21) p.n ∧
      D.F=core (a.registers 106165) ∧ D.H=H p ∧ frob (D.B-physicalB p.n s)≤eta p ∧
      (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧ D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧ D.eigenvals=physicalValues p.n s ∧ physicalB p.n a=physicalB p.n s ∧ physicalE p.n a=physicalE p.n s ∧
      (∀ x,x<s.indices 31 → a.memory x=s.memory x) ∧ s.indices 31≤a.indices 31 ∧
      a.indices 21+2*(p.n*p.n)=G ∧ a.indices 16+2≤G ∧
      NLAPolynomialDegree.readComplex a.memory (a.indices 16) 0=(a.registers 106165:ℂ) :=by
  let s0:MachineState:={s with pc:=0}
  have stored:StoredRound p A base j s0:=stored_round_frame cp.stored rfl (fun _ _=>rfl)
  have ctl:RoundControls p s0:=⟨cp.controls.level,cp.controls.radius,cp.controls.delta,cp.controls.scanRadius,
    cp.controls.threshold,cp.controls.allowance⟩
  obtain ⟨old,prior,sel,_,_,_,obs⟩:=scan_stored_round stored ctl
  obtain ⟨b,r0,f0,pred,ff,X,W,V⟩:=cp.prediction
  have ff0:sel.indices 114016=2:=(observed_decision_stable pred obs X.symm W.symm V.symm).1.symm.trans (ff.symm.trans flag)
  obtain ⟨t,G,a,D,ex,ha,price,num,ef,x,w,pol,B,Fh,Hh,move,keep,floor,u,res,mem,reg,ix⟩:=
    execute_current_numerators sch hq stored ctl rfl obs ff0
  obtain ⟨dim,grows,low,ports,ctrl⟩:=saved_source_frame res ctl mem reg ix
  obtain ⟨v,r,f,scan,hf,ob,flagF,X',W',V',B',E',cv⟩:=rescan_after_source obs ctrl dim grows low
    (fun k hk=>ports k (by simp [sourcePorts] at hk ⊢;tauto))
  have depth: NLAIndividualReferenceSelector.depth r≤2048*p.n*p.L+2:=
    (equal_observed_depth obs ob X' W' V').le.trans (stored_selector_depth stored obs)
  have d0:(starterInput s0).indices 0=p.n:=(starter_routing s0).2.2.2.2.1.trans obs.dimension
  obtain ⟨coreSpan,_,matrixSpan⟩:=NLARootOldPoleInitialRuntimeOutputViews.output_spans res
  rw [d0] at matrixSpan
  have ms:a.indices 21+2*(p.n*p.n)=G:=by rw [ef,ix 21 (by decide),ix 31 (by decide)];exact matrixSpan
  have fs:a.indices 16+2≤G:=by rw [ef,ix 16 (by decide),ix 31 (by decide)];exact coreSpan
  have cw:NLAPolynomialDegree.readComplex a.memory (a.indices 16) 0=(a.registers 106165:ℂ):=by rw [mem,ix 16 (by decide),reg];exact res.core_words
  refine ⟨_,v,G,a,r,f,_,D,execute_sequence _ _ _ _ _ _ _ ex ha scan,halted_sequence _ _ _ hf,rfl,?_,
    scan,hf,ob,ctrl,flagF.trans ff0,num,ef,x.trans X'.symm,w.trans W'.symm,pol.trans V'.symm,B,Fh,Hh,
    move,keep,floor,x,w,pol,B',E',low,grows,ms,fs,cw⟩
  change t+1+v≤_
  unfold starterSelectionCost
  have dep:=Nat.mul_le_mul_left (p.n+1) (show NLAIndividualReferenceSelector.depth r+1≤2048*p.n*p.L+3 by omega)
  omega
end NLARootBatch.ReferenceStarter
end
