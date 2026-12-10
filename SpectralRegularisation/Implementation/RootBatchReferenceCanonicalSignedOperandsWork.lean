module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialRetainedBaseWork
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

open NLARootBatch.ActualTrial
theorem canonical_signed_operands {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃ (t G:ℕ)(a ready marked gram f:MachineState)(D:SourceData p.n 1 1),
      execute (originalStagedStaticBatch sch) t {s with pc:=0}=some f ∧ Halted (originalStagedStaticBatch sch) f ∧
      RoundObservation p A base j a ready marked ∧ marked.indices 114016=2 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧
      StoredMatrix (physicalX p.n f*diagonal (physicalValues p.n f)*physicalW p.n f) 120001 f ∧
      f.indices 120001=s.indices 120001 ∧ f.indices 120001+2*p.n*p.n≤s.indices 31 ∧ f.indices 118000=s.indices 118000 ∧
      f.indices 118000+2*p.n*p.n≤s.indices 31 ∧ physicalE p.n f=physicalE p.n s ∧
      f.indices 183049≤gram.indices 31 ∧
      (∀side:Bool,gram.indices 31≤f.indices (referenceSignCachePort side) ∧ gram.indices 31≤f.indices (colSlot side) ∧ gram.indices 31≤f.indices (biasSlot side)) ∧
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
  have staticPtr : f.indices 120001=a.indices 120001 :=
    ((fields 120001 (by decide)).1).trans ((stationary_gram_addresses grams 120001 (by decide)).trans (stationary_scan_addresses scan 120001 (by decide)))
  have eqB:=staticPtr.trans (ptr _ (by decide))
  have eqE:f.indices 118000=s.indices 118000:=((fields _ (by decide)).1).trans ep
  have B_live:=cp.stored.live.current
  have E_live:=cp.stored.live.proxy
  have baseline:=retained_baseline obs D dx dw dp obs.live.current staticPtr (up.trans growth)
    (fun z hz=>(mem z (hz.trans_le up)).trans (old z hz))
  have literal:StoredMatrix (physicalX p.n f*diagonal (physicalValues p.n f)*physicalW p.n f) 120001 f:=by
    change StoredMatrix (physicalX p.n c*diagonal (physicalValues p.n c)*physicalW p.n c) 120001 f
    rw [F.source.physical_right,F.source.physical_left,F.source.physical_poles,←dx,←dw,←dp]
    exact baseline
  have proxy:physicalE p.n f=physicalE p.n s:=by
    rw [←orig]
    unfold physicalE
    rw [show f.indices 118000=b.indices 118000 from (fields _ (by decide)).1]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem (by change g.indices 118000+2*p.n*p.n≤g.indices 31;simpa only [Nat.mul_assoc] using live)
  have fFloor:f.indices 183049=g.indices 183049:=(fields _ (by decide)).1
  have before:g.indices 183049≤g.indices 31:=by
    have low:=placement false
    have endBank:=(bank false).span
    omega
  have final:f.indices 31≤raw.indices 31+1300*(p.n+1)^3:=by
    change c.indices 31≤_
    change c.indices 31≤g.indices 31+18*p.n^2+8*p.n at limit
    nlinarith only [limit,gramArea,Nat.zero_le (p.n^2),Nat.zero_le (p.n^3),Nat.zero_le p.n]
  have run2:=execute_sequence (stagedLogAndGrams sch) prepareSignsAndProxy {s with pc:=0} (relocateState (stagedLogRescan sch).length g) c (t+1+v+1+u) h run halt ex
  exact ⟨_,G,a,ready,raw,g,f,D,run2,halted_sequence _ _ _ hc,obs,flag2,dx,dw,dp,literal,eqB,eqB.symm ▸ B_live,eqE,eqE.symm ▸ E_live,proxy,fFloor.le.trans before,fun side=>⟨above side,(fresh side).1,(fresh side).2⟩,exactG,cap,exactFront,depthBound,final⟩
end NLARootBatch.Log.Pack
end
