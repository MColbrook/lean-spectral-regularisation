module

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
def protectedStoppedSpatialPair {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(ks:List ℕ):=
  sequenceProgram (originalStagedStaticBatch sch) (guardedSpatialPair (183049::ks))
theorem protected_pair_from_checkpoint {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(ks:List ℕ)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃ (t v u h b G:ℕ)(a ready marked orig f:MachineState)(D:SourceData p.n 1 1)(Q R X Y:CMatrix p.n),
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
      execute (protectedStoppedSpatialPair sch ks) (((t+1+v+1+u)+1+h)+1+b) {s with pc:=0}=some f ∧ Halted (protectedStoppedSpatialPair sch ks) f ∧
      execute (originalStagedStaticBatch sch) ((t+1+v+1+u)+1+h) {s with pc:=0}=some orig ∧ Halted (originalStagedStaticBatch sch) orig ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+2*sideCost p.n p.L 1+observedGramClock p.n (groupCount level) d τ+21+integerBankClock p.n d prec ∧
      h≤525500*p.n^2*p.L+8+7*(signSetupSaves.length+proxySetupSaves.length) ∧
      b≤11+(cost false+1+cost true)+7*(safeSpatialGuards (183049::ks)).length ∧
      RoundObservation p A base j a ready marked ∧ marked.indices 114016=2 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧
      QRPrefix le_rfl (basis false) (fun i=>2^level i) Q R ∧ QRPrefix le_rfl (basis true) (fun i=>2^level i) X Y ∧
      (∀o,IntegerGramBank p.n d prec (extendR (if o then Y else R)) (f.indices (mantissaPort o)) f) ∧
      SpatialBankWords p.n d τ prec f ∧ SourceView p.n lv D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧
      (∀side:Bool,ResidentSpatialSide side (sortedLowPole D lv side d) prec T floor (orig.indices 31+(if side then directoryWordCount T k else 0)) (extendR (if side then Y else R)) f) ∧
      f.indices 190520=orig.indices 31 ∧ f.indices 190523=orig.indices 31+directoryWordCount T k ∧ f.indices 190522=k ∧
      floor≤f.indices 31 ∧ (∀i,i<orig.indices 31 → f.memory i=orig.memory i) ∧
      (∀i∈staticCarry,i<194000 → i∉[190520,190522,190523] → f.indices i=orig.indices i) ∧
      (∀i∈staticCarry,f.registers i=orig.registers i) ∧
      f.indices 31≤floor+extra false+extra true ∧ f.indices 31≤orig.indices 31+50000*(T+1)*(k+1)^2 ∧
      (∀i∈safeSpatialGuards (183049::ks),f.indices i=orig.indices i ∧ f.registers i=orig.registers i) ∧
      (∀side,f.indices 183049≤f.indices (mantissaPort side)) ∧ f.indices 183049≤orig.indices 31:=by
  obtain ⟨t,v,u,h,G,a,ready,marked,raw,orig,D,Q,R,X,Y,M,initial,hinit,t1,t2,t3,t4,obs,sel,dx,dw,dv,_,_,_,_,_,_,_,qr,ql,banks,head,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,scal,numer,span,placement⟩:=stopped_static_spatial_placement sch hq cp flag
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
  obtain ⟨b,f,run,hf,bill,books,view,input,wf,right,left,width,floor,ram,ports,reals,cap,guard⟩:=
    protected_complete_spatial_pair (183049::ks) D lv (fun side=>extendR (if side then Y else R)) a0 rfl words (high_count_le _ _) p.order so num span
      (fun side=>(observed_low_suffix_geometry obs sel D dv side (spatialCutoff p.n)).2.1) bs
  let out:=relocateState (originalStagedStaticBatch sch).length f
  have grow:orig.indices 31≤out.indices 31:=(Nat.le_add_right _ _).trans floor
  have fl:out.indices 183049=orig.indices 183049:=(guard 183049 (by simp [safeSpatialGuards,staticSpatialOutputs])).1
  have mp(side:Bool):out.indices (mantissaPort side)=orig.indices (mantissaPort side):=by cases side <;>exact ports _ (by decide) (by decide) (by decide)
  refine ⟨t,v,u,h,b,G,a,ready,marked,orig,out,D,Q,R,X,Y,execute_sequence _ _ _ _ _ _ _ initial hinit run,
    halted_sequence _ _ _ hf,initial,hinit,t1,t2,t3,t4,bill,obs,sel,dx,dw,dv,qr,ql,?_,?_,?_,?_,span.trans grow,?_,right,left,width,floor,ram,ports,reals,cap,?_,guard,(fun side=>by rw [fl,mp];exact placement side),?_⟩
  · intro o;have pt:out.indices (mantissaPort o)=orig.indices (mantissaPort o):=by cases o <;>exact ports _ (by decide) (by decide) (by decide)
    rw [pt];exact (banks o).copy grow ram
  · exact ⟨wf.dimension,wf.cutoff,wf.requested,wf.threshold,wf.depth,wf.terms,wf.width,wf.bits,wf.mesh,wf.shift,wf.radix⟩
  · exact view.transport view.live (fun _ _=>rfl) (fun _ _=>rfl)
  · exact input.transport (fun _ _=>rfl) (fun _ _=>rfl)
  · intro side;exact (books side).transport (Nat.le_refl _) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  · have kn:=initial_spatial_added_bound (spatialCutoff p.n+14) (p.n-d)
    change f.indices 31≤orig.indices 31+2*directoryWordCount _ _+_+_ at cap
    simp only [numeratorWidth,ite_self] at cap
    change f.indices 31≤orig.indices 31+50000*(spatialCutoff p.n+14+1)*(p.n-d+1)^2
    omega
  · rw [fl];exact (placement false).trans ((Nat.le_add_right _ _).trans (banks false).span)
end NLARootBatch.MomentGeometry
end
