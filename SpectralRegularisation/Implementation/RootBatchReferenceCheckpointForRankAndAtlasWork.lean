module

public import SpectralRegularisation.Implementation.RootBatchReferenceConcreteRankSpatialGuardWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteProtectedSpatialPairWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStoppedSpatialPlacementWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInitialSpatialAddedBoundWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothSpatialFromInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStoppedSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowSuffixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 35000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.ReferenceStarter
 NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
 NLARootRecurrentSelector NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootBatch.LocalTarget
 NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootMixedQR
 NLARootBatch.GroupDriver NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootBatch.Packed NLARootBatch.Proxy
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators
theorem checkpoint_for_rank_and_atlas {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃ (t v u h b G:ℕ)(a ready marked raw orig f:MachineState)(D:SourceData p.n 1 1)(Q R X Y:CMatrix p.n)(M:Bool→ℕ→ℕ→ℤ),
      let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
      let level:=orderedLevel lv
      let τ:=spatialCutoff p.n
      let d:=highCount level τ
      let prec:=momentPrecision τ p.n
      let k:=p.n-d
      let T:=τ+14
      let F:=orig.indices 180013
      let floor:=orig.indices 31+2*directoryWordCount T k
      let cost:=fun side=>staticSideBudget p.n k T (momentPackingBits p.n prec) (∑i∈Finset.range k,rowPriceAt D side lv (d+i))+10
      let extra:=fun side=>staticCacheAdded k (numeratorWidth side 1 1) T+queryAdded k (numeratorWidth side 1 1) T
      let basis:=fun side i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i)
      execute (protectedStoppedSpatialPair sch originalRankSpatialPorts) (((t+1+v+1+u)+1+h)+1+b) {s with pc:=0}=some f ∧ Halted (protectedStoppedSpatialPair sch originalRankSpatialPorts) f ∧
      execute (originalStagedStaticBatch sch) ((t+1+v+1+u)+1+h) {s with pc:=0}=some orig ∧ Halted (originalStagedStaticBatch sch) orig ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+2*sideCost p.n p.L 1+observedGramClock p.n (groupCount level) d τ+21+integerBankClock p.n d prec ∧
      h≤525500*p.n^2*p.L+8+7*(signSetupSaves.length+proxySetupSaves.length) ∧
      b≤11+(cost false+1+cost true)+7*(safeSpatialGuards (183049::originalRankSpatialPorts)).length ∧
      RoundObservation p A base j a ready marked ∧ marked.indices 114016=2 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧
      (D.H=H p ∧
      D.B=logMatrix D.X₀ D.W₀ D.eigenvals 0 G orig.memory ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      AcceptedLedger p ⟨D.B,physicalE p.n s⟩ ⟨D.B,physicalE p.n s⟩ 0 D.eigenvals ∧
      LoggedReference p 0 G D.X₀ D.W₀ D.eigenvals orig ∧ BasesBeforeLog p.n G orig ∧
      ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then Y else R) d (orig.indices 180013) orig ∧
      OriginalReferenceCaches orig lv D.X₀ D.W₀ D.eigenvals (orig.indices 180013) ∧ SignGroupDirectory level orig ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M orig ∧ orig.registers 131163=penaltyMesh p ∧
      (∀side,∀i<p.n,∀j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ)) ∧
      (∀side,∀i j:Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (physicalE p.n s i j)|≤penaltyMesh p) ∧
      s.indices 31≤G ∧ recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤raw.indices 31 ∧ raw.indices 31≤orig.indices 31 ∧
      orig.indices 31≤raw.indices 31+18*p.n^2+8*p.n ∧ (∀side:Bool,raw.indices 31≤orig.indices (referenceSignCachePort side) ∧
        raw.indices 31≤orig.indices (colSlot side) ∧ raw.indices 31≤orig.indices (biasSlot side)) ∧
      orig.indices 118000=s.indices 118000 ∧ orig.indices 91010=p.L ∧ orig.registers 90000=p.delta ∧ orig.registers 106180=p.radius ∧
      (∀i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧ (∃q entries,CachedReferenceFactors lv D.X₀ D.W₀ orig Q R X Y q entries) ∧ recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤orig.indices 183040 ∧
      (∀i∈([114003,114352,180013]:List ℕ),recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤orig.indices i)) ∧
      QRPrefix le_rfl (basis false) (fun i=>2^level i) Q R ∧ QRPrefix le_rfl (basis true) (fun i=>2^level i) X Y ∧
      (∀o,IntegerGramBank p.n d prec (extendR (if o then Y else R)) (f.indices (mantissaPort o)) f) ∧
      SpatialBankWords p.n d τ prec f ∧ SourceView p.n lv D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧
      (∀side:Bool,ResidentSpatialSide side (sortedLowPole D lv side d) prec T floor (orig.indices 31+(if side then directoryWordCount T k else 0)) (extendR (if side then Y else R)) f) ∧
      f.indices 190520=orig.indices 31 ∧ f.indices 190523=orig.indices 31+directoryWordCount T k ∧ f.indices 190522=k ∧
      floor≤f.indices 31 ∧ (∀i,i<orig.indices 31 → f.memory i=orig.memory i) ∧
      (∀i∈staticCarry,i<194000 → i∉[190520,190522,190523] → f.indices i=orig.indices i) ∧
      (∀i∈staticCarry,f.registers i=orig.registers i) ∧
      f.indices 31≤floor+extra false+extra true ∧ f.indices 31≤orig.indices 31+50000*(T+1)*(k+1)^2 ∧
      (∀i∈safeSpatialGuards (183049::originalRankSpatialPorts),f.indices i=orig.indices i ∧ f.registers i=orig.registers i) ∧
      (∀side,f.indices 183049≤f.indices (mantissaPort side)) ∧ f.indices 183049≤orig.indices 31:=by
  obtain ⟨t,v,u,h,G,a,ready,marked,raw,orig,D,Q,R,X,Y,M,initial,hinit,t1,t2,t3,t4,obs,sel,dx,dw,dv,dh,dB,first,retained,ledger,log,bases,qr,ql,banks,head,
    caches,groups,pen,mesh,mBound,mClose,gStart,stagefit,rawgrow,rawsize,cacheSpan,proxy,order,delta,radius,mask,mass,cutle,factorCache,spaceStart,sources,scal,numer,span,placement⟩:=stopped_static_spatial_placement sch hq cp flag
  let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let d:=highCount (orderedLevel lv) (spatialCutoff p.n)
  let prec:=momentPrecision (spatialCutoff p.n) p.n
  let a0:MachineState:={orig with pc:=0}
  have num:NumeratorInputs D G a0:=numer.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have so:SourceView p.n lv D.X₀ D.W₀ D.eigenvals (orig.indices 180013) a0:=head.source.transport head.source.live (fun _ _=>rfl) (fun _ _=>rfl)
  have words:SpatialBankWords p.n d (spatialCutoff p.n) prec a0:=
    ⟨scal.dimension,scal.cutoff,scal.requested,scal.threshold,scal.depth,scal.terms,scal.width,scal.bits,scal.mesh,scal.shift,scal.radix⟩
  have bs (side:Bool):IntegerGramBank p.n d prec (extendR (if side then Y else R)) (a0.indices (mantissaPort side)) a0:=
    (banks side).copy le_rfl (fun _ _=>rfl)
  obtain ⟨b,f,run,hf,bill,boooriginalRankSpatialPorts,view,input,wf,right,left,width,floor,ram,ports,reals,cap,guard⟩:=
    protected_complete_spatial_pair (183049::originalRankSpatialPorts) D lv (fun side=>extendR (if side then Y else R)) a0 rfl words (high_count_le _ _) p.order so num span
      (fun side=>(observed_low_suffix_geometry obs sel D dv side (spatialCutoff p.n)).2.1) bs
  let out:=relocateState (originalStagedStaticBatch sch).length f
  have grow:orig.indices 31≤out.indices 31:=(Nat.le_add_right _ _).trans floor
  have fl:out.indices 183049=orig.indices 183049:=(guard 183049 (by simp [safeSpatialGuards,staticSpatialOutputs])).1
  have mp(side:Bool):out.indices (mantissaPort side)=orig.indices (mantissaPort side):=by cases side <;>exact ports _ (by decide) (by decide) (by decide)
  refine ⟨t,v,u,h,b,G,a,ready,marked,raw,orig,out,D,Q,R,X,Y,M,execute_sequence _ _ _ _ _ _ _ initial hinit run,
    halted_sequence _ _ _ hf,initial,hinit,t1,t2,t3,t4,bill,obs,sel,dx,dw,dv,⟨dh,dB,first,retained,ledger,log,bases,head,caches,groups,pen,mesh,mBound,mClose,gStart,stagefit,rawgrow,rawsize,cacheSpan,proxy,order,delta,radius,mask,mass,cutle,factorCache,spaceStart,sources⟩,qr,ql,?_,?_,?_,?_,span.trans grow,?_,right,left,width,floor,ram,ports,reals,cap,?_,guard,(fun side=>by rw [fl,mp];exact placement side),?_⟩
  · intro o;have pt:out.indices (mantissaPort o)=orig.indices (mantissaPort o):=by cases o <;>exact ports _ (by decide) (by decide) (by decide)
    rw [pt];exact (banks o).copy grow ram
  · exact ⟨wf.dimension,wf.cutoff,wf.requested,wf.threshold,wf.depth,wf.terms,wf.width,wf.bits,wf.mesh,wf.shift,wf.radix⟩
  · exact view.transport view.live (fun _ _=>rfl) (fun _ _=>rfl)
  · exact input.transport (fun _ _=>rfl) (fun _ _=>rfl)
  · intro side;exact (boooriginalRankSpatialPorts side).transport (Nat.le_refl _) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  · have kn:=initial_spatial_added_bound (spatialCutoff p.n+14) (p.n-d)
    change f.indices 31≤orig.indices 31+2*directoryWordCount _ _+_+_ at cap
    simp only [numeratorWidth,ite_self] at cap
    change f.indices 31≤orig.indices 31+50000*(spatialCutoff p.n+14+1)*(p.n-d+1)^2
    omega
  · rw [fl];exact (placement false).trans ((Nat.le_add_right _ _).trans (banks false).span)
end NLARootBatch.MomentGeometry
end
