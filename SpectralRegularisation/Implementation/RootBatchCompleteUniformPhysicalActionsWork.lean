module

public import SpectralRegularisation.Implementation.RootBatchConcreteBudgetPaymentsWork
public import SpectralRegularisation.Implementation.RootBatchUniformRankScansWork
public import SpectralRegularisation.Implementation.RootBatchActionFromMeasuredRankFeesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
namespace NLARootBatch.MixedReference
open NLABalancedRecoveryStageSequence Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
 NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootPhaseParameters NLARootBatch.ReferenceStarter
 NLARootBatch.Gather NLARootBatch.Log.Correction NLARootBatch.Log.Pack NLARootBatch.MomentGeometry
 NLARootTerminalContinuation NLARootTerminalCompact NLARootBatch.LocalTarget

/-- All four fixed programs are chosen before the original input. The first
phase initializes on the actual stopped checkpoint. The following scan, strict
update and terminal correction use the stored rank state at each visit. -/
theorem exists_complete_priced_batch_actions :
    ∃ (batch:Program) (phase bill:Parameters→ℝ) (P B:ℝ),
      UniformPricedBatchActionsWithSelectedRows batch phase bill P B:=by
  obtain ⟨q,w,sch,H,hq,hH,query⟩:=uniform_rank_scans
  obtain ⟨eq,ew,finishSch,adoptC,he,hwidth,gap,hA,adopt⟩:=uniform_retained_adoption
  obtain ⟨backend⟩:=exists_uniform_backend_below_238
  obtain ⟨Z,hZ,exit⟩:=priced_return_from_scored_rank finishSch he hwidth gap adopt 0
  let c:=Nat.clog 2 (2*(2200+3*w*q^2)+851301)+3
  let F:=2*(853500+3*w*q^2)+1500
  let Q:=measuredRankCoefficient F c H strictCountConstant
  let U:=fullSignedCommitConstant backend (c+82)
  let Y:ℝ:=(32*stoppedSetupCoefficient q w+20004:ℕ)
  let C:=max 0 (max Q (max U (max Z Y)))
  let D:=max Z Y
  have C0:0≤C:=le_max_left _ _
  have D0:0≤D:=hZ.le.trans (le_max_left _ _)
  have qc:Q≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have uc:U≤C:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have zc:Z≤C:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have yc:Y≤C:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let score:=originalCountedRank sch
  let update:=resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)
  let finish:=sequenceProgram (physicalExitMatrices finishSch) (chooseExit finishSch)
  let start:=stoppedRankProgram sch
  let phase:Parameters→ℝ:=fun p=>(5*roundedPhase p C:ℕ)
  let bill:Parameters→ℝ:=fun p=>(4*roundedFinal p C D:ℕ)
  refine ⟨measuredBatchProgram start score update finish,phase,bill,5*(C+11),4*(D+C+22),by positivity,by positivity,
    fun p=>⟨by dsimp only [phase];positivity,by dsimp only [bill];positivity⟩,?_,?_,?_⟩
  · intro p A base fast
    have n1:1≤p.n:=by have:=p.order;omega
    have tau:=spatial_cutoff_real p.n n1
    apply measured_batch_action start score update finish ((c+82)*(p.L+1)) (roundedPhase p C) (roundedFinal p C D)
      (by unfold roundedPhase;omega) (by unfold roundedFinal;omega) (phaseK_positive p.n)
    intro j s cp lay flag
    obtain ⟨b,t,f,run,hf,entry,_,cut,log,anchor,bill₀⟩:=stopped_rank_entry_with_initial_anchor sch hq cp flag lay.front fast
    have initCost:=complete_stopped_setup_clock p.n (spatialCutoff p.n) p.L (stoppedSetupCoefficient q w) t n1 p.level_positive tau.2.le bill₀
    have y0:0≤Y:=by dsimp only [Y];positivity
    have paid:=pay_reference_setup_or_exit p C D Y y0 yc (le_max_right _ _) t initCost.1 (by simpa only [Y,finalScale,mul_assoc] using initCost.2)
    have front:=candidate_frontier_after_anchor p.level_positive anchor (le_refl (b.anchor+1500*(p.n+1)^3))
    refine ⟨b,t,f,run,hf,entry,paid.1,paid.2,?_,?_,?_⟩
    · intro k a e pc limit
      obtain ⟨u,v,ex,hv,state,addr,cost⟩:=query F c b cp fast cut front log e pc limit
      exact ⟨u,v,ex,hv,state,addr,pay_measured_part p C Q C0 qc u cost⟩
    · intro k a r digits within enough
      obtain ⟨u,v,ex,hv,e,cost⟩:=priced_scored_commit backend b cp fast r within enough digits
      exact ⟨u,v,ex,hv,e,pay_measured_signed p C U uc u (by simpa only [U,phaseScale,mul_assoc] using cost)⟩
    · intro k a r limit stop
      obtain ⟨u,v,ex,hv,out,capFee,endFee⟩:=exit b cp fast r limit stop
      have pay:=pay_reference_setup_or_exit p C D Z hZ.le zc (le_max_left _ _) u (by simpa using capFee) (by simpa only [Nat.add_zero,finalScale,mul_assoc] using endFee)
      exact ⟨u,v,ex,hv,out,fun _=>pay.2,fun _=>pay.1⟩
  · intro p _
    simpa only [phase,phaseScale,NLARootGlobalExponentBudget.localOverheadExponent,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using uniform_rounded_phase_tariff p C C0
  · intro p _
    simpa only [bill,finalScale,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using uniform_rounded_final_tariff p C D C0 D0
end NLARootBatch.MixedReference
end
