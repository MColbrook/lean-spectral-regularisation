module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredStoppedRankEntryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInitialAnchorPolynomialWork
public import SpectralRegularisation.Implementation.RootBatchLimitsFromActualCheckpointWork
public import SpectralRegularisation.Implementation.RootBatchRankWitnessesAtControlWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalStoppedRankEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
 NLARootBatch.MomentConstruction NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.Log NLARootBatch.Log.Pack
 NLARootBatch.Gather NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootTerminalContinuation NLARootTerminalCompact
theorem stopped_rank_entry_with_initial_anchor {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2)(compact:s.indices 31=compactEnd p.n)(fast:accelerated p):
    ∃ (b:ObservedBatch p A base j s) (t:ℕ) (f:MachineState),
      execute (stoppedRankProgram sch) t {s with pc:=0}=some f ∧ Halted (stoppedRankProgram sch) f ∧
      b.Entry 0 f ∧ Function.Injective b.original.eigenvals ∧ b.cut*spatialCutoff p.n≤322*p.n*p.L ∧
      Nat.clog 2 (b.anchor+1)≤(Nat.clog 2 (2*(2200+3*w*q^2)+851301)+3)*(p.L+1) ∧
      b.anchor≤(853500+3*w*q^2)*(p.n+1)^3*(p.L+1) ∧
      t≤10000*(p.n+1)+4+stoppedSetupCoefficient q w*p.n^2*(spatialCutoff p.n+14)*(p.L+1):=by
  obtain ⟨u,a,run,hf,fee,cpa,marker,cap,mode,top,_,_,B,E⟩:=prepare_stopped_limits cp fast
  obtain ⟨b,v,f,go,halt,old,uniq,small,log,price⟩:=original_stopped_rank_entry sch hq cpa (marker.trans flag) (top.trans compact) mode cap
  have rank:a.indices 107710≤p.n:=cap.le.trans (NLARootPhaseParameters.phaseK_upper _ (by have:=p.order;omega))
  have pol:=start_static_rank_frontier_bound sch hq cpa (marker.trans flag) (top.trans compact) rank go halt
  have atAnchor:b.anchor≤(853500+3*w*q^2)*(p.n+1)^3*(p.L+1):=old.frontier ▸ pol
  let c:=b.for_original_checkpoint B E
  let out:=relocateState prepareStoppedLimits.length f
  have entry:c.Entry 0 f:=b.entry_for_original_checkpoint B E old
  have joined:c.Entry 0 out:=entry.at_pc _
  exact ⟨c,u+1+v,out,execute_sequence _ _ _ _ _ _ _ run hf go,halted_sequence _ _ _ halt,
    joined,uniq,small,log,atAnchor,by omega⟩
end NLARootBatch.ReferenceStarter
end
