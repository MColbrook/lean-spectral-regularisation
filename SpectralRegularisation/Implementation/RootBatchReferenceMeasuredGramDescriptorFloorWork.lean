module

public import SpectralRegularisation.Implementation.RootBatchMeasuredGramSourceRangeWork
public import SpectralRegularisation.Implementation.RootBatchSourceBoundsAcrossReferenceGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReusableOriginalMomentBanksWork
public import SpectralRegularisation.Implementation.RootBatchImmutableFactorCacheWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredGramAndRealHeadInputWork
public import SpectralRegularisation.Implementation.RootBatchPersistentSignGroupDirectoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootMixedQR
  NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLAResolventTrueVectors NLARootBatch.GroupDriver
  NLARootBatch.FinalQ NLARootBatch.MomentGeometry
open NLARootBatch.ExactHead NLAFFTClientCauchyDenseCanonicalData
open NLARootBatch.ReferenceStarter
open scoped Matrix.Norms.L2Operator InnerProduct

/-- Two genuine measured low Grams of the two sorted QR factors from the same observed batch exit. -/
theorem measured_gram_above_descriptors {p:Parameters} {A base:CMatrix p.n} {j v r l G:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2) (D:SourceData p.n r l)
    (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s) (mp:D.eigenvals=physicalValues p.n s)
    (num:NumeratorInputs D G s) (words:G≤s.indices 31):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let τ:=spatialCutoff p.n
    let d:=highCount level τ
    let prec:=momentPrecision τ p.n
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃(u w:ℕ)(a f:MachineState)(Q R U V:CMatrix p.n),
      execute actualBatchGroupSources u {selected with pc:=0}=some a ∧ Halted actualBatchGroupSources a ∧
      execute observedGramProgram w {a with pc:=0}=some f ∧ Halted observedGramProgram f ∧
      execute referenceBothGramProgram (u+1+w) {selected with pc:=0}=some (relocateState actualBatchGroupSources.length f) ∧
      Halted referenceBothGramProgram (relocateState actualBatchGroupSources.length f) ∧
      u+1+w≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+
        observedGramClock p.n (groupCount level) d τ+20 ∧
      QRPrefix le_rfl (x false) (fun i=>2^level i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^level i) U V ∧
      (∀ side,a.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram p.n d prec
        (extendR (if side then V else R)) (f.indices (gramResultPort side)) f) ∧
      f.indices 180000=p.n ∧ f.indices 185150=d ∧ f.indices 186203=prec ∧ f.indices 185151=τ ∧ f.indices 190302=τ+14 ∧ f.indices 190379=taylorDepth τ p.n ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧
      SignGroupDirectory level f ∧
      ReferenceHeadView levels D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧
      s.indices 31≤f.indices 31 ∧ (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ y,y<s.indices 31 → f.memory y=s.memory y) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
      (∃q raw,CachedReferenceFactors levels D.X₀ D.W₀ f Q R U V q raw) ∧ s.indices 31≤f.indices 183040 ∧ s.indices 31≤f.indices 114003 ∧ s.indices 31≤f.indices 114352 ∧ s.indices 31≤f.indices 180013 ∧ f.indices 183049≤f.indices 31:=by
  intro levels level τ d prec x
  obtain ⟨u,a,Q,R,U,V,q,raw,first,ha,price,qr,ul,pan,tails,basis,unused,count,rdim,view,inputs,_,_,_,_,before,sep,metadataSpan,top,arena,banks,rows,dim,_,mem,tailLive,freshQ⟩:=
    original_reusable_moment_banks obs controls scan done flag D mx mw mp num words
  let c:MachineState:={a with pc:=0}
  let X:=fun side:Bool=>extendR (if side then V else R)
  have live(side:Bool):c.indices (gramRBank side)+2*(p.n*p.n)≤c.indices 31:=(banks side).1.trans arena
  obtain ⟨w,f,second,hf,stable,cost,grams,N,K,B,threshold,depth,taylor,exactCut,spent,ok,same,protect⟩:=
    observed_grams_head_addresses obs flag c rfl dim D.dimension X live (fun side=>(banks side).2.1)
      (fun side=>(banks side).2.2) count rows
  have liveG:G≤c.indices 31:=words.trans (before.trans arena)
  have startView:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (a.indices 180013) c:=view.transport view.live (fun _ _=>rfl) (fun _ _=>rfl)
  have startInputs:NumeratorInputs D G c:=inputs.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have growth:c.indices 31≤f.indices 31:=by have first:=(grams false).1;have limit:=(grams false).2.span;omega
  obtain ⟨vFinal,nFinal⟩:=view_after_observed_grams second growth same startView startInputs liveG
  have directory:f.indices 180013=a.indices 180013:=observed_gram_source_frame second _ (by decide)
  have storedBank(side:Bool):StoredMat ((if side then V else R).transpose) (trianglePort side) c:=by
    constructor
    · funext i j
      change NLAPolynomialDegree.readComplex a.memory (a.indices (if side then 178111 else 178241)) (i.val*p.n+j.val)=(if side then V else R) j i
      simpa [extendR,j.isLt,i.isLt] using (banks side).2.1 j.val j.isLt i.val i.isLt
    · exact live side
  have moved(side:Bool):StoredMat ((if side then V else R).transpose) (trianglePort side) f:=
    (storedBank side).move (stable side) growth same
  have initialDir:SignGroupDirectory level c:=⟨count,metadataSpan.trans arena,rows⟩
  have nextDir:=initialDir.retain (observed_gram_source_frame second _ (by decide)) directory growth same
  have scene:ReferenceHeadView levels D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f:=
    ⟨N,K,moved,directory ▸ vFinal⟩
  have factors:ReferenceFactorDirectory levels D.X₀ D.W₀ c Q R U V q raw:=
    ⟨by rw [mx,mw];exact qr,by rw [mx,mw];exact ul,(fun side g=>(pan side g).1),tails,basis,unused,count,rdim,sep,metadataSpan,tailLive,top,freshQ⟩
  have original:CachedReferenceFactors levels D.X₀ D.W₀ c Q R U V q raw:=by
    unfold CachedReferenceFactors;rw [with_factor_order (s:=c) rdim];exact factors
  have retained:=cached_factors_after_prefix (f:=f) original (observed_keeps_factor_cache second) growth same
  have low:f.indices 183040=c.indices 183040:=observed_keeps_factor_cache second _ (by decide)
  have lowS:=ranges_through_all_reference_groups obs controls scan done flag D mx mw mp num words first ha
  have normP:f.indices 114003=a.indices 114003:=observed_gram_source_frame second 114003 (by decide)
  have sortP:f.indices 114352=a.indices 114352:=observed_gram_source_frame second 114352 (by decide)
  refine ⟨u,w,a,f,Q,R,U,V,first,ha,second,hf,execute_sequence _ _ _ _ _ _ _ first ha second,
    halted_sequence _ _ _ hf,?_,qr,ul,grams,N,K,B,threshold,depth,taylor,exactCut,spent,ok,nextDir,scene,directory ▸ vFinal,nFinal,liveG.trans growth,(before.trans arena).trans growth,same,?_,protect,⟨q,raw,retained⟩,low.symm ▸ before,normP.symm ▸ lowS.1,sortP.symm ▸ lowS.2.1,directory.symm ▸ lowS.2.2,(observed_keeps_factor_cache second 183049 (by decide)).symm ▸ top.trans growth⟩
  · change w≤observedGramClock p.n (groupCount level) d τ at cost;omega
  · intro y hy;exact (same y (hy.trans_le (before.trans arena))).trans (mem y hy)
end NLARootBatch.MomentConstruction
end
