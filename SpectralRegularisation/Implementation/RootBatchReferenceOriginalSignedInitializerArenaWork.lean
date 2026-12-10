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

theorem stopped_static_spatial_placement_with_arena {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃(t v u h G:ℕ)(a ready raw g f:MachineState)(D:SourceData p.n 1 1)(Q R U V:CMatrix p.n)(M:Bool→ℕ→ℕ→ℤ),
      let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
      let levels:=orderedLevel lv
      let τ:=spatialCutoff p.n
      let d:=highCount levels τ
      let prec:=momentPrecision τ p.n
      let x:=fun side i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i)
      execute (originalStagedStaticBatch sch) ((t+1+v+1+u)+1+h) {s with pc:=0}=some f ∧ Halted (originalStagedStaticBatch sch) f ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+2*sideCost p.n p.L 1+observedGramClock p.n (groupCount levels) d τ+21+integerBankClock p.n d prec ∧
      h≤525500*p.n^2*p.L+8+7*(signSetupSaves.length+proxySetupSaves.length) ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧
      a.indices 31=recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n) ∧
      raw.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (a.indices 31)+5*p.n+NLAIndividualReferenceSelector.depth ready ∧
      NLAIndividualReferenceSelector.depth ready≤2048*p.n*p.L+2 ∧ f.indices 31≤raw.indices 31+1300*(p.n+1)^3 ∧
      RoundObservation p A base j a ready raw ∧ raw.indices 114016=2 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧ D.H=H p ∧
      D.B=logMatrix D.X₀ D.W₀ D.eigenvals 0 G f.memory ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      AcceptedLedger p ⟨D.B,physicalE p.n s⟩ ⟨D.B,physicalE p.n s⟩ 0 D.eigenvals ∧
      LoggedReference p 0 G D.X₀ D.W₀ D.eigenvals f ∧ BasesBeforeLog p.n G f ∧
      QRPrefix le_rfl (x false) (fun i=>2^levels i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^levels i) U V ∧
      (∀side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (f.indices (mantissaPort side)) f) ∧
      ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      OriginalReferenceCaches f lv D.X₀ D.W₀ D.eigenvals (f.indices 180013) ∧ SignGroupDirectory levels f ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧ f.registers 131163=penaltyMesh p ∧
      (∀side,∀i<p.n,∀j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ)) ∧
      (∀side,∀i j:Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (physicalE p.n s i j)|≤penaltyMesh p) ∧
      s.indices 31≤G ∧ recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤g.indices 31 ∧ g.indices 31≤f.indices 31 ∧
      f.indices 31≤g.indices 31+18*p.n^2+8*p.n ∧ (∀side:Bool,g.indices 31≤f.indices (referenceSignCachePort side) ∧
        g.indices 31≤f.indices (colSlot side) ∧ g.indices 31≤f.indices (biasSlot side)) ∧
      f.indices 118000=s.indices 118000 ∧ f.indices 91010=p.L ∧ f.registers 90000=p.delta ∧ f.registers 106180=p.radius ∧
      (∀i:Fin p.n,i.val<d ↔ τ<2^(levels i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧ (∃q entries,CachedReferenceFactors lv D.X₀ D.W₀ f Q R U V q entries) ∧ recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤f.indices 183040 ∧
      (∀i∈([114003,114352,180013]:List ℕ),recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤f.indices i) ∧ SpatialBankWords p.n d τ prec f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧ (∀side,f.indices 183049≤f.indices (mantissaPort side)) :=by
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
  have sameWords:logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G c.memory=
    logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G g.memory:=log_matrix_before _ _ _ log.logLive mem
  have dirptr:c.indices 180013=g.indices 180013:=ports _ (by decide)
  have run2:=execute_sequence (stagedLogAndGrams sch) prepareSignsAndProxy {s with pc:=0} (relocateState (stagedLogRescan sch).length g) c (t+1+v+1+u) h run halt ex
  have store:StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f:=
    ⟨planes.dim,planes.kb,planes.bias,planes.radix,planes.width,planes.tables,planes.cols,planes.biases⟩
  have sF:OriginalReferenceCaches f level D.X₀ D.W₀ D.eigenvals (f.indices 180013):=by
    change OriginalReferenceCaches f level D.X₀ D.W₀ D.eigenvals (c.indices 180013)
    rw [dirptr,dx,dw,dp];exact signs.transport le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have hf0:ReferenceHeadView level D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d0 (f.indices 180013) f:=by
    change ReferenceHeadView _ _ _ _ _ _ (c.indices 180013) f;rw [dirptr,dx,dw,dp];exact F.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have storedLog:LoggedReference p 0 G D.X₀ D.W₀ D.eigenvals f:=by rw [dx,dw,dp];exact {logF with}
  have immutable(i:ℕ)(hi:i∈factorCachePorts):f.indices i=g.indices i:=by
    simp only [factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact ports _ (by decide)
    · exact ports _ (by decide)
    · exact ports _ (by decide)
    · exact ports _ (by decide)
    · exact (fields _ (by decide)).1
  have oldStatic:CachedReferenceFactors level D.X₀ D.W₀ f Q R U V qtail entries:=
    cached_factors_after_prefix (s:=g) (f:=f) static immutable growth mem
  have bound:recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤f.indices 183040:=by
    rw [immutable 183040 (by decide),←cap];exact slotLow
  have aboveStage(i:ℕ)(hi:i∈([114003,114352,180013]:List ℕ)):recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤f.indices i:=by
    rw [←cap];simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact (ports 114003 (by decide)).symm ▸ normLow
    · exact (ports 114352 (by decide)).symm ▸ sortLow
    · exact (ports 180013 (by decide)).symm ▸ metaLow
  have wordF:SpatialBankWords p.n d0 (spatialCutoff p.n) prec0 f:=
    ⟨(ports _ (by decide)).trans words.dimension,((fields _ (by decide)).1).trans words.cutoff,
     ((fields _ (by decide)).1).trans words.requested,((fields _ (by decide)).1).trans words.threshold,
     ((fields _ (by decide)).1).trans words.depth,((fields _ (by decide)).1).trans words.terms,
     ((fields _ (by decide)).1).trans words.width,((fields _ (by decide)).1).trans words.bits,
     ((fields _ (by decide)).2).trans words.mesh,((fields _ (by decide)).2).trans words.shift,
     ((fields _ (by decide)).2).trans words.radix⟩
  have nu:NumeratorInputs D G f:=by
    apply NumeratorInputs.transport (g:=f) numer (fun i hi=>(show f.memory i=g.memory i from mem i (hi.trans_le liveG)))
    intro i hi
    have safe:NLARootBatch.MomentConstruction.avoidsIndexSet prepareSignsAndProxy ([181210,181211,181212,181213]:List ℕ).contains:=by
      exact prepared_signs_proxy_numerator_safe
    apply NLARootBatch.MomentConstruction.index_set_frame _ _ safe ex
    simpa using hi
  have boundFinal:f.indices 31≤raw.indices 31+1300*(p.n+1)^3:=by
    change c.indices 31≤_
    change c.indices 31≤g.indices 31+18*p.n^2+8*p.n at limit
    nlinarith only [limit,gramArea,Nat.zero_le (p.n^2),Nat.zero_le (p.n^3),Nat.zero_le p.n]
  refine ⟨t,v,u,h,G,a,ready,raw,g,f,D,Q,R,U,V,M,run2,halted_sequence _ _ _ hc,t1,t2,?_,price,exactG,cap,exactFront,depthBound,boundFinal,obs,flag2,dx,dw,dp,dh,?_,dist,keep,ledger,
    storedLog,⟨bases.right,bases.left,bases.nodes⟩,qr,ul,?_,hf0,sF,⟨directory.count,directory.span,directory.rows⟩,store,mesh,range,?_,g0,cap ▸ up,growth,limit,
    fun side=>⟨above side,(fresh side).1,(fresh side).2⟩,((fields _ (by decide)).1).trans ep,((fields _ (by decide)).1).trans depth,
    ((fields _ (by decide)).2).trans δ,((fields _ (by decide)).2).trans radius,cut,mass,ok,⟨qtail,entries,oldStatic⟩,bound,aboveStage,wordF,nu,liveG.trans growth,?_⟩
  · omega
  · rw [dx,dw,dp];exact mat.trans sameWords.symm
  · intro side;exact (Bs side).copy le_rfl (fun _ _=>rfl)
  · change ∀side,∀i j:Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (physicalE p.n s i j)|≤penaltyMesh p
    have eq:physicalE p.n b=physicalE p.n s:=orig;rw [←eq];exact approx
  · intro side;have pp:f.indices (mantissaPort side)=g.indices (mantissaPort side):=by cases side <;>exact (fields _ (by decide)).1
    rw [pp,immutable 183049 (by decide)];exact placement side
end NLARootBatch.Log.Pack
end
