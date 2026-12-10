module

public import SpectralRegularisation.Implementation.RootBatchReferenceStagedGramPlacementWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFullIntegerGramArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedRescanExactArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceIntegerGramsAfterDescriptorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStagedSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramSourceRangeWork
public import SpectralRegularisation.Implementation.RootBatchStagedOriginalGramHistoryWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramReusableFactorsWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryLogAndIntegerGramsWork
public import SpectralRegularisation.Implementation.RootBatchCheckedStagedLogRescanWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithSignDirectoryWork
public import SpectralRegularisation.Implementation.RootBatchInitialSpectralLedgerFromFloorWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithHeadReadoutWork

@[expose] public section
noncomputable section
open NLARootBatch.ReferenceStarter
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
open NLARootRecurrentSelector NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry NLARootBatch.ExactHead
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootMixedQR
  NLARootBatch.GroupDriver NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator InnerProduct

theorem staged_history_gram_placement_with_arena {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}(cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃(t v u G:ℕ)(a ready raw f:MachineState)(D:SourceData p.n 1 1)(Q R U V:CMatrix p.n),
      let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
      let levels:=orderedLevel lv
      let τ:=spatialCutoff p.n
      let d:=highCount levels τ
      let prec:=momentPrecision τ p.n
      let x:=fun side i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i)
      execute (stagedLogAndGrams sch) (t+1+v+1+u) {s with pc:=0}=some (relocateState (stagedLogRescan sch).length f) ∧
      Halted (stagedLogAndGrams sch) (relocateState (stagedLogRescan sch).length f) ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+144 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L 1+sideCost p.n p.L 1+
        observedGramClock p.n (groupCount levels) d τ+21+integerBankClock p.n d prec ∧
      G=NLARootOldPoleInitialRuntime.arenaEnd q w p.n (s.indices 31) ∧
      raw.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd p.n (a.indices 31)+5*p.n+NLAIndividualReferenceSelector.depth ready ∧
      NLAIndividualReferenceSelector.depth ready≤2048*p.n*p.L+2 ∧ f.indices 31≤raw.indices 31+1200*(p.n+1)^3 ∧
      RoundObservation p A base j a ready raw ∧ RoundControls p a ∧ raw.indices 114016=2 ∧
      execute secondSelector v {a with pc:=0}=some raw ∧ execute referenceIntegerGrams u {raw with pc:=0}=some f ∧
      physicalE p.n a=physicalE p.n s ∧ BasesBeforeLog p.n G a ∧ s.indices 31≤G ∧
      (∀i,i∈[120001,120002,120003,120004,118000] → a.indices i=s.indices i) ∧
      LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) a ∧
      OldNumeratorBuffer p.n a ∧ a.indices 187300=recordBase p.n G (s.indices 107710+1) ∧ a.indices 187303=a.indices 31 ∧ a.indices 31=recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n) ∧ a.indices 31≤f.indices 31 ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧ D.H=H p ∧
      D.B=logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G f.memory ∧
      (∀i,((2:ℝ)^starterEvaluationBits p)⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) ∧
      frob (D.B-physicalB p.n s)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      AcceptedLedger p ⟨D.B,physicalE p.n s⟩ ⟨D.B,physicalE p.n s⟩ 0 D.eigenvals ∧ 8*G0 p≤‖D.B.charpoly.discr‖ ∧
      QRPrefix le_rfl (x false) (fun i=>2^levels i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^levels i) U V ∧
      (∀ side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (f.indices (mantissaPort side)) f) ∧
      SignGroupDirectory levels f ∧ ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      NumeratorInputs D G f ∧ (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(levels i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧ (∃q entries,CachedReferenceFactors lv D.X₀ D.W₀ f Q R U V q entries) ∧ a.indices 31≤f.indices 183040 ∧ a.indices 31≤f.indices 114003 ∧ a.indices 31≤f.indices 114352 ∧ a.indices 31≤f.indices 180013 ∧ SpatialBankWords p.n d τ prec f ∧ G≤f.indices 31 ∧ (∀side,f.indices 183049≤f.indices (mantissaPort side)) :=by
  obtain ⟨t,v,G,a,ready,raw,b,D,go,hb,restart,time,scanCost,exactG,exactFront,depth,scan,hr,obs,ctrl,flag2,book,below,initial,ports,num,words,buf,start,cutoff,cap,dx,dw,dp,dh,mat,floors,dist,keep,disc,_,proxyEq,_⟩:=
    staged_log_allocation_and_frames_with_arena sch hq cp flag
  obtain ⟨u,f,Q,R,U,V,run,hf,cost,gramArea,qr,ul,bank,_,_,_,_,_,_,_,cut,spent,ok,dir,head,_,numer,groom,growth,mem,static,slotLow,normLow,sortLow,metaLow,hw,lower⟩:=
    integer_gram_stored_after_descriptors_with_arena obs ctrl scan hr flag2 D (by have:=p.order;omega) (by have:=p.order;omega) dx dw dp num words
  have run':execute referenceIntegerGrams u {b with pc:=0}=some f:=restart ▸ run
  have fm:=log_matrix_before (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) book.logLive mem
  refine ⟨t,v,u,G,a,ready,raw,f,D,Q,R,U,V,execute_sequence (stagedLogRescan sch) referenceIntegerGrams {s with pc:=0} b f (t+1+v) u go hb run',halted_sequence (stagedLogRescan sch) referenceIntegerGrams f hf,
    time,scanCost,cost,exactG,exactFront,depth,gramArea,obs,ctrl,flag2,scan,run,proxyEq,below,initial,ports,book,buf,start,cutoff,cap,growth,dx,dw,dp,dh,mat.trans fm.symm,floors,dist,keep,?_ ,disc,qr,ul,bank,dir,head,numer,mem,cut,spent,ok,static,slotLow,normLow,sortLow,metaLow,hw,groom,lower⟩
  exact initial_ledger_from_discriminant D.B (physicalE p.n s) D.eigenvals disc floors
end NLARootBatch.Log.Pack
end
