module

public import SpectralRegularisation.Implementation.RootBatchIntegerGramSourceRangeWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredGramSourceRangeWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredGramReusableFactorsWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramsWithHeadReadoutWork
public import SpectralRegularisation.Implementation.RootBatchTrueDirectoryThroughTailGramsWork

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
open NLARootBatch.ReferenceStarter
open scoped Matrix.Norms.L2Operator InnerProduct


open NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseCanonicalData

/-- The spatial and fixed-point parameters used by the two actual integer Gram banks. -/
structure SpatialBankWords (n d τ p:ℕ)(a:MachineState):Prop where
  dimension : a.indices 180000=n
  cutoff : a.indices 185150=d
  requested : a.indices 186203=p
  threshold : a.indices 185151=τ
  depth : a.indices 190302=τ+14
  terms : a.indices 190379=taylorDepth τ n
  width : a.indices 187462=n-d
  bits : a.indices 187463=momentPackingBits n p
  mesh : a.registers 187464=groupMesh (momentPackingBits n p)
  shift : a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ)
  radix : a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ)

/- Refines RootBatchIntegerGramSourceRangeWork.integer_gram_source_ranges on its same execution. -/
theorem integer_gram_spatial_words {p:Parameters} {A base:CMatrix p.n} {j v r l G:ℕ} {s ready selected:MachineState}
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
    ∃(t:ℕ)(f:MachineState)(Q R U V:CMatrix p.n),
      execute referenceIntegerGrams t {selected with pc:=0}=some f ∧ Halted referenceIntegerGrams f ∧
      t≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+
        observedGramClock p.n (groupCount level) d τ+21+integerBankClock p.n d prec ∧
      QRPrefix le_rfl (x false) (fun i=>2^level i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^level i) U V ∧
      (∀ side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (f.indices (mantissaPort side)) f) ∧
      f.indices 187462=p.n-d ∧ f.indices 187463=momentPackingBits p.n prec ∧
      f.registers 187464=groupMesh (momentPackingBits p.n prec) ∧
      f.registers 187465=(groupMantissa (momentPackingBits p.n prec):ℝ) ∧
      f.registers 187466=((2^(26*momentPackingBits p.n prec):ℕ):ℝ) ∧
      f.indices 180000=p.n ∧ f.indices 185150=d ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧
      SignGroupDirectory level f ∧
      ReferenceHeadView levels D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧
      s.indices 31≤f.indices 31 ∧ (∀ y,y<s.indices 31 → f.memory y=s.memory y) ∧
      (∃q raw,CachedReferenceFactors levels D.X₀ D.W₀ f Q R U V q raw) ∧ s.indices 31≤f.indices 183040 ∧ s.indices 31≤f.indices 114003 ∧ s.indices 31≤f.indices 114352 ∧ s.indices 31≤f.indices 180013 ∧ SpatialBankWords p.n d τ prec f:=by
  intro levels level τ d prec x
  obtain ⟨u,w,a,f,Q,R,U,V,_,_,_,_,full,hFull,price,qr,ul,grams,N,Dcnt,P,T,dep,terms,exactCut,spent,ok,book0,head,src,num,live,priorGrowth,_,oldRoot,_,⟨tail,rwQ,factors⟩,baseline,normLow,sortLow,metaLow⟩:=
    measured_gram_source_ranges obs controls scan done flag D mx mw mp num words
  let h:MachineState:={relocateState actualBatchGroupSources.length f with pc:=0}
  let B:=fun side:Bool=>extendR (if side then V else R)
  have gm(side:Bool):MeasuredTailGram p.n d prec (B side) (h.indices (gramResultPort side)) h:=
    (grams side).2.copy le_rfl (fun _ _=>rfl)
  have bound:∀ side,∀ i j:Fin (p.n-d),‖((tailMatrix d p.n (B side))ᴴ*tailMatrix d p.n (B side)) i j‖≤16:=by
    intro side;cases side
    · exact observed_true_gram_bounds obs flag false Q R d qr
    · exact observed_true_gram_bounds obs flag true U V d ul
  obtain ⟨v,g,run,hg,clock,ib,compact,bits,mesh,shift,radix,top,mem,cut,order,ptrs,backup⟩:=
    both_measured_integer_banks h rfl p.n d prec B N Dcnt P (by have:=p.order;omega) gm bound
  let out:=relocateState referenceBothGramProgram.length g
  have grown:h.indices 31≤g.indices 31:=by rw [top];omega
  have source:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (h.indices 180013) h:=
    src.transport src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have input:NumeratorInputs D G h:=num.transport (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨vFinal,nFinal⟩:=view_after_integer_grams run grown mem source input live
  have dir:out.indices 180013=h.indices 180013:=integer_gram_source_frame run _ (by decide)
  have dir0:SignGroupDirectory level h:=⟨book0.count,book0.span,book0.rows⟩
  have dirG:SignGroupDirectory level out:=dir0.retain (integer_gram_source_frame run _ (by decide)) dir grown mem
  have bank(side:Bool):StoredMat ((if side then V else R).transpose) (trianglePort side) h:=
    (head.banks side).move rfl le_rfl (fun _ _=>rfl)
  have finalBank(side:Bool):StoredMat ((if side then V else R).transpose) (trianglePort side) out:=by
    have stable:g.indices (trianglePort side)=h.indices (trianglePort side):=quantized_gram_head_reads run _ (by cases side <;> decide)
    exact (bank side).move stable grown mem
  have oldView:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (out.indices 180013) out:=by
    rw [dir];exact vFinal.transport vFinal.live (fun _ _=>rfl) (fun _ _=>rfl)
  have stage:CachedReferenceFactors levels D.X₀ D.W₀ h Q R U V tail rwQ:=
    cached_factors_after_prefix factors (fun _ _=>rfl) le_rfl (fun _ _=>rfl)
  have kept:CachedReferenceFactors levels D.X₀ D.W₀ out Q R U V tail rwQ:=
    cached_factors_after_prefix stage (fun i hi=>integers_keep_factor_cache run i hi) grown mem
  have basePtr:out.indices 183040=h.indices 183040:=integers_keep_factor_cache run _ (by decide)
  have normP:out.indices 114003=h.indices 114003:=integer_gram_source_frame run 114003 (by decide)
  have sortP:out.indices 114352=h.indices 114352:=integer_gram_source_frame run 114352 (by decide)
  have keep(i:ℕ)(hi:i∈([186203,185151,190302,190379]:List ℕ)):out.indices i=h.indices i:=by
    have safe:NLARootBatch.MomentConstruction.avoidsIndexSet quantizeBothGrams ([186203,185151,190302,190379]:List ℕ).contains:=by
      unfold NLARootBatch.MomentConstruction.avoidsIndexSet;decide +kernel
    exact NLARootBatch.MomentConstruction.index_set_frame _ _ safe run (by simpa using hi)
  refine ⟨_,out,Q,R,U,V,execute_sequence _ _ _ _ _ _ _ full hFull run,halted_sequence _ _ _ hg,?_,qr,ul,?_,
    compact,bits,mesh,shift,radix,order,cut,exactCut,spent,ok,dirG,⟨order,cut,finalBank,oldView⟩,oldView,nFinal.transport (fun _ _=>rfl) (fun _ _=>rfl),live.trans grown,priorGrowth.trans grown,?_,⟨tail,rwQ,kept⟩,basePtr.symm ▸ baseline,normP.symm ▸ normLow,sortP.symm ▸ sortLow,dir.symm ▸ metaLow,⟨order,cut,(keep _ (by decide)).trans P,(keep _ (by decide)).trans T,(keep _ (by decide)).trans dep,(keep _ (by decide)).trans terms,compact,bits,mesh,shift,radix⟩⟩
  · change u+1+w+1+v≤_; change u+1+w≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+observedGramClock p.n (groupCount level) d τ+20 at price;change v≤ integerBankClock p.n d prec at clock;omega
  · intro side;exact (ib side).copy le_rfl (fun _ _=>rfl)
  · intro y hy;exact (mem y (hy.trans_le priorGrowth)).trans (oldRoot y hy)
end NLARootBatch.MomentConstruction
end
