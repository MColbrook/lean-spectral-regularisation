module

public import SpectralRegularisation.Implementation.RootBatchCheckedStagedLogRescanWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedLogExactBankWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRescanExactArenaWork
public import SpectralRegularisation.Implementation.RootBatchOriginalLoggedRescanWork
public import SpectralRegularisation.Implementation.RootBatchOriginalLogAndStagingWork
public import SpectralRegularisation.Implementation.RootAssemblyCheckpointNumeratorSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
open NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator

theorem staged_log_allocation_and_frames_with_arena {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃(t v G:ℕ)(a ready raw f:MachineState)(D:SourceData p.n 1 1),
      execute (stagedLogRescan sch) (t+1+v) {s with pc:=0}=some f ∧ Halted (stagedLogRescan sch) f ∧ {f with pc:=0}={raw with pc:=0} ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧
      raw.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (a.indices 31)+5*p.n+NLAIndividualReferenceSelector.depth ready ∧
      NLAIndividualReferenceSelector.depth ready≤2048*p.n*p.L+2 ∧
      execute secondSelector v {a with pc:=0}=some raw ∧ Halted secondSelector raw ∧ RoundObservation p A base j a ready raw ∧
      RoundControls p a ∧ raw.indices 114016=2 ∧ LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) a ∧
      BasesBeforeLog p.n G a ∧ s.indices 31≤G ∧ (∀i,i∈[120001,120002,120003,120004,118000] → a.indices i=s.indices i) ∧ NumeratorInputs D G a ∧ G≤a.indices 31 ∧ OldNumeratorBuffer p.n a ∧ a.indices 187300=recordBase p.n G (s.indices 107710+1) ∧ a.indices 187303=a.indices 31 ∧ a.indices 31=recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n) ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧ D.H=H p ∧
      D.B=logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G a.memory ∧
      (∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖ ∧ physicalB p.n a=physicalB p.n s ∧ physicalE p.n a=physicalE p.n s ∧
      (∀x,x<s.indices 31 → a.memory x=s.memory x):=by
  let s0:MachineState:={s with pc:=0}
  have st:StoredRound p A base j s0:=stored_round_frame cp.stored rfl (fun _ _=>rfl)
  have ctl:RoundControls p s0:=⟨cp.controls.level,cp.controls.radius,cp.controls.delta,cp.controls.scanRadius,cp.controls.threshold,cp.controls.allowance⟩
  obtain ⟨old,pre,sel,_,_,_,obs⟩:=scan_stored_round st ctl
  obtain ⟨b,r0,f0,pred,ff,X,W,V⟩:=cp.prediction
  have hflag:sel.indices 114016=2:=(observed_decision_stable pred obs X.symm W.symm V.symm).1.symm.trans (ff.symm.trans flag)
  obtain ⟨t,G,a,D,go,hg,time,baseEq,ctrl,dim,up,ports,view,bases,base0,num,buf,bufStart,cutoff,cap,dx,dw,dp,dh,mat,floors,mv,disc,floor,mem⟩:=staged_log_with_base sch hq st ctl rfl obs hflag
  obtain ⟨v,ready,raw,ex,hf,area,rObs,fl,X',W',V',B',E',price⟩:=rescan_after_source_with_arena obs ctrl dim up mem ports
  have depth: NLAIndividualReferenceSelector.depth ready≤2048*p.n*p.L+2:=(equal_observed_depth obs rObs X' W' V').le.trans (stored_selector_depth st obs)
  have bound: G≤a.indices 31:=by have h:=view.logLive;unfold recordBase at h;omega
  refine ⟨t,v,G,a,ready,raw,_,D,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hf,rfl,time,?_,baseEq,area,depth,ex,hf,rObs,ctrl,fl.trans hflag,?_,bases,base0,ports,num,bound,buf,bufStart,cutoff,cap,
    dx.trans X'.symm,dw.trans W'.symm,dp.trans V'.symm,dh,?_,floors,mv,disc,floor,B',E',mem⟩
  · have nd:NLAIndividualReferenceSelector.depth ready+1≤2048*p.n*p.L+3:=by omega
    exact price.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1000 (Nat.add_le_add_left (Nat.mul_le_mul_left (p.n+1) nd) _)) _)
  · rw [X',W',V'];exact view
  · rw [X',W',V'];exact mat
end NLARootBatch.Log.Pack
end
