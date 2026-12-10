module

public import SpectralRegularisation.Implementation.RootBatchReferenceIntegerGramsAfterDescriptorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFullMeasuredGramArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothIntegerGramLocationsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredGramDescriptorFloorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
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

theorem integer_gram_stored_after_descriptors_with_arena {p:Parameters} {A base:CMatrix p.n} {j v r l G:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2) (D:SourceData p.n r l)(rs:r≤p.n)(ls:l≤p.n)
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
        observedGramClock p.n (groupCount level) d τ+21+integerBankClock p.n d prec ∧ f.indices 31≤selected.indices 31+1200*(p.n+1)^3 ∧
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
      (∃q raw,CachedReferenceFactors levels D.X₀ D.W₀ f Q R U V q raw) ∧ s.indices 31≤f.indices 183040 ∧ s.indices 31≤f.indices 114003 ∧ s.indices 31≤f.indices 114352 ∧ s.indices 31≤f.indices 180013 ∧ SpatialBankWords p.n d τ prec f ∧ (∀side,f.indices 183049≤f.indices (mantissaPort side)):=by
  intro levels level τ d prec x
  have originalNumerator:=num
  obtain ⟨u,w,a,f,Q,R,U,V,_,_,_,_,full,hFull,price,qr,ul,grams,N,Dcnt,P,T,dep,terms,exactCut,spent,ok,book0,head,src,num,live,priorGrowth,_,oldRoot,_,⟨tail,rwQ,factors⟩,baseline,normLow,sortLow,metaLow,hfloor⟩:=
    measured_gram_above_descriptors obs controls scan done flag D mx mw mp num words
  obtain ⟨_,_,_,measured,_,_,_,_,_,_,_,_,sameRun,sameH,_,_,_,measuredCap,_⟩:=
    actual_reference_gram_inputs_with_arena_with_arena obs controls scan done flag D rs ls mx mw mp originalNumerator words
  have sameEnd:=congrArg (fun e:MachineState=>e.indices 31) (execute_halted_trace_unique _ _ _ _ _ _ full sameRun hFull sameH).2
  change f.indices 31=measured.indices 31 at sameEnd
  let h:MachineState:={relocateState actualBatchGroupSources.length f with pc:=0}
  let B:=fun side:Bool=>extendR (if side then V else R)
  have gm(side:Bool):MeasuredTailGram p.n d prec (B side) (h.indices (gramResultPort side)) h:=
    (grams side).2.copy le_rfl (fun _ _=>rfl)
  have bound:∀ side,∀ i j:Fin (p.n-d),‖((tailMatrix d p.n (B side))ᴴ*tailMatrix d p.n (B side)) i j‖≤16:=by
    intro side;cases side
    · exact observed_true_gram_bounds obs flag false Q R d qr
    · exact observed_true_gram_bounds obs flag true U V d ul
  obtain ⟨v,g,run,hg,clock,ib,compact,bits,mesh,shift,radix,top,mem,cut,order,ptrs,backup,rightBank,leftBank⟩:=
    both_integer_gram_locations h rfl p.n d prec B N Dcnt P (by have:=p.order;omega) gm bound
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
  have finalCap:g.indices 31≤selected.indices 31+1200*(p.n+1)^3:=by
    change g.indices 31=f.indices 31+4*((p.n-d)*(p.n-d)) at top
    have bound:=Nat.mul_le_mul (Nat.sub_le p.n d) (Nat.sub_le p.n d)
    nlinarith only [top,sameEnd,measuredCap,bound,Nat.zero_le (p.n^2),Nat.zero_le (p.n^3),Nat.zero_le p.n]
  refine ⟨_,out,Q,R,U,V,execute_sequence _ _ _ _ _ _ _ full hFull run,halted_sequence _ _ _ hg,?_,finalCap,qr,ul,?_,
    compact,bits,mesh,shift,radix,order,cut,exactCut,spent,ok,dirG,⟨order,cut,finalBank,oldView⟩,oldView,nFinal.transport (fun _ _=>rfl) (fun _ _=>rfl),live.trans grown,priorGrowth.trans grown,?_,⟨tail,rwQ,kept⟩,basePtr.symm ▸ baseline,normP.symm ▸ normLow,sortP.symm ▸ sortLow,dir.symm ▸ metaLow,⟨order,cut,(keep _ (by decide)).trans P,(keep _ (by decide)).trans T,(keep _ (by decide)).trans dep,(keep _ (by decide)).trans terms,compact,bits,mesh,shift,radix⟩,?_⟩
  · change u+1+w+1+v≤_; change u+1+w≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+observedGramClock p.n (groupCount level) d τ+20 at price;change v≤ integerBankClock p.n d prec at clock;omega
  · intro side;exact (ib side).copy le_rfl (fun _ _=>rfl)
  · intro y hy;exact (mem y (hy.trans_le priorGrowth)).trans (oldRoot y hy)
  · intro side;have pf:out.indices 183049=h.indices 183049:=integers_keep_factor_cache run _ (by decide)
    rw [pf];cases side
    · exact rightBank.symm ▸ hfloor
    · exact leftBank.symm ▸ hfloor.trans (Nat.le_add_right _ _)
end NLARootBatch.MomentConstruction
end
