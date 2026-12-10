module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoppedSpatialPlacementWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedHistoryTotalArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedGramPlacementWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStoppedSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchStagedHistorySourceRangesWork
public import SpectralRegularisation.Implementation.RootBatchStagedOriginalFactorsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalStaticWithNumeratorArenasWork
public import SpectralRegularisation.Implementation.RootBatchStagedOriginalGramHistoryWork
public import SpectralRegularisation.Implementation.RootBatchStationaryProxyAndLogAfterGramsWork
public import SpectralRegularisation.Implementation.RootBatchLedgerAndIntegerGramsAfterSigningSetupWork

@[expose] public section
noncomputable section
open NLARootBatch.ReferenceStarter
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 240000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
 NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
 NLARootRecurrentSelector NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry NLARootBatch.ExactHead
 NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootMixedQR
 NLARootBatch.GroupDriver NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootBatch.Packed NLARootBatch.Proxy
open scoped Matrix.Norms.L2Operator InnerProduct

theorem signed_frontier_trace {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃ (ticks G:ℕ)(a ready marked f:MachineState),
      execute (originalStagedStaticBatch sch) ticks {s with pc:=0}=some f ∧ Halted (originalStagedStaticBatch sch) f ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧
      a.indices 31=recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n) ∧
      marked.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (a.indices 31)+5*p.n+NLAIndividualReferenceSelector.depth ready ∧
      NLAIndividualReferenceSelector.depth ready≤2048*p.n*p.L+2 ∧ f.indices 31≤marked.indices 31+1300*(p.n+1)^3 :=by
  obtain ⟨t,v,u,G,a,ready,raw,g,D,Q,R,U,V,run,halt,t1,t2,t3,exactG,exactFront,depthBound,gramArea,obs,ctl,flag2,scan,grams,e0,b0,g0,ptr,book,_,_,_,cap,up,dx,dw,dp,dh,mat,_,dist,keep,ledger,_,qr,ul,bank,dir,head,numer,old,cut,mass,ok,⟨qtail,entries,static⟩,slotLow,normLow,sortLow,metaLow,words,liveG,placement⟩:=
    staged_history_gram_placement_with_arena sch hq cp flag
  let b:MachineState:={relocateState (stagedLogRescan sch).length g with pc:=0}
  let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let d0:=highCount (orderedLevel level) (spatialCutoff p.n)
  let prec0:=momentPrecision (spatialCutoff p.n) p.n
  have hh:ReferenceHeadView level (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) (fun side=>if side then V else R) d0 (g.indices 180013) g:=by
    rw [←dx,←dw,←dp];exact head
  obtain ⟨log,below,ep,live,orig,energy,depth,δ,radius,_,_⟩:=real_controls_after_gram cp ctl book b0 g0 (ptr _ (by decide)) e0 scan grams hh up old
  have hd:SignGroupDirectory (orderedLevel level) b:=⟨dir.count,dir.span,dir.rows⟩
  have view:=hh.source.transport (g:=b) hh.source.live (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨h,c,M,ex,hc,price,planes,mesh,range,approx,signs,directory,first,next,front,fresh,mem,fields,ports⟩:=
    prepare_signs_and_proxy obs flag2 (a:=b) rfl energy log.dim depth δ live hh.dim view hd
  let f:=relocateState (stagedLogAndGrams sch).length c
  have bits:∀side,IntegerGramBank p.n d0 prec0 (extendR (if side then V else R)) (g.indices (mantissaPort side)) g:=bank
  obtain ⟨growth,limit,logF,bases,F,Bs,above⟩:=after_static_reference_preparation (b:=c) hh log below bits first next front mem fields ports
  have afterSign : c.indices 31≤g.indices 31+18*p.n^2+8*p.n:=limit
  have delta : 18*p.n^2+8*p.n≤100*(p.n+1)^3:=by nlinarith only [Nat.zero_le (p.n^2),Nat.zero_le (p.n^3),Nat.zero_le p.n]
  have final:f.indices 31≤raw.indices 31+1300*(p.n+1)^3:=by change c.indices 31≤_; omega
  have run2:=execute_sequence (stagedLogAndGrams sch) prepareSignsAndProxy {s with pc:=0} (relocateState (stagedLogRescan sch).length g) c (t+1+v+1+u) h run halt ex
  exact ⟨_,G,a,ready,raw,f,run2,halted_sequence _ _ _ hc,exactG,cap,exactFront,depthBound,final⟩
end NLARootBatch.Log.Pack
end
