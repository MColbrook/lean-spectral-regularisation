module

public import SpectralRegularisation.Implementation.RootBatchDenseRThroughReferenceGroupsWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredGramSourceRangeWork
public import SpectralRegularisation.Implementation.RootBatchIntegerGramSourceRangeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 36000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootMixedQR
  NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLAResolventTrueVectors NLARootBatch.GroupDriver
  NLARootBatch.FinalQ NLARootBatch.MomentGeometry NLARootBatch.ReferenceStarter
open scoped Matrix.Norms.L2Operator InnerProduct

theorem measured_gram_dense_r_intervals {p:Parameters} {A base:CMatrix p.n} {j v r l G ticks:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2) (D:SourceData p.n r l)
    (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s) (mp:D.eigenvals=physicalValues p.n s)
    (input:NumeratorInputs D G s) (words:G≤s.indices 31)
    (actual:execute referenceBothGramProgram ticks {selected with pc:=0}=some h)
    (stop:Halted referenceBothGramProgram h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 183040 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 183040 := by
  obtain ⟨u,a,Q,R,U,V,q,raw,first,ha,price,qr,ul,pan,tails,basis,unused,count,rdim,view,inputs,_,_,_,_,before,sep,metadataSpan,top,arena,banks,rows,dim,_,mem,tailLive,freshQ⟩:=
    original_reusable_moment_banks obs controls scan done flag D mx mw mp input words
  let c:MachineState:={a with pc:=0}
  let X:=fun side:Bool=>extendR (if side then V else R)
  have live(side:Bool):c.indices (gramRBank side)+2*(p.n*p.n)≤c.indices 31:=(banks side).1.trans arena
  obtain ⟨w,f,second,hf,stable,_⟩:=
    observed_grams_head_addresses obs flag c rfl dim D.dimension X live (fun side=>(banks side).2.1)
      (fun side=>(banks side).2.2) count rows
  have full:=execute_sequence _ _ _ _ _ _ _ first ha second
  have hFull:=halted_sequence actualBatchGroupSources observedGramProgram f hf
  have bounds:=dense_r_intervals_through_reference_groups obs controls scan done flag D mx mw mp input words first ha
  have right:f.indices 178241=a.indices 178241:=by simpa [gramRBank,c] using stable false
  have left:f.indices 178111=a.indices 178111:=by simpa [gramRBank,c] using stable true
  have slot:f.indices 183040=a.indices 183040:=observed_keeps_factor_cache second _ (by decide)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual full stop hFull).2
  rw [eq]
  change s.indices 31≤f.indices 178241 ∧ s.indices 31≤f.indices 178111 ∧
    f.indices 178241+2*(p.n*p.n)≤f.indices 183040 ∧ f.indices 178111+2*(p.n*p.n)≤f.indices 183040
  rw [right,left,slot]
  exact bounds

theorem integer_gram_dense_r_intervals {p:Parameters} {A base:CMatrix p.n} {j v r l G ticks:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2) (D:SourceData p.n r l)
    (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s) (mp:D.eigenvals=physicalValues p.n s)
    (input:NumeratorInputs D G s) (words:G≤s.indices 31)
    (actual:execute referenceIntegerGrams ticks {selected with pc:=0}=some h)
    (stop:Halted referenceIntegerGrams h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 183040 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 183040 := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let level:=orderedLevel levels
  let τ:=spatialCutoff p.n
  let d:=highCount level τ
  let prec:=momentPrecision τ p.n
  obtain ⟨u,w,a,f,Q,R,U,V,_,_,_,_,full,hFull,price,qr,ul,grams,N,Dcnt,P,_,_,_,exactCut,spent,ok,book0,head,src,num,live,priorGrowth,_,oldRoot,_,factors,baseline,normLow,sortLow,metaLow⟩:=
    measured_gram_source_ranges obs controls scan done flag D mx mw mp input words
  let b:MachineState:={relocateState actualBatchGroupSources.length f with pc:=0}
  let Rs:=fun side:Bool=>extendR (if side then V else R)
  have gm(side:Bool):MeasuredTailGram p.n d prec (Rs side) (b.indices (gramResultPort side)) b:=
    (grams side).2.copy le_rfl (fun _ _=>rfl)
  have bound:∀side,∀i j:Fin (p.n-d),‖((tailMatrix d p.n (Rs side))ᴴ*tailMatrix d p.n (Rs side)) i j‖≤16:=by
    intro side
    cases side
    · exact observed_true_gram_bounds obs flag false Q R d qr
    · exact observed_true_gram_bounds obs flag true U V d ul
  obtain ⟨v,g,go,hg,clock,ib,compact,bits,mesh,shift,radix,top,mem,cut,order,ptrs,backup⟩:=
    both_measured_integer_banks b rfl p.n d prec Rs N Dcnt P (by have:=p.order;omega) gm bound
  have bounds:=measured_gram_dense_r_intervals obs controls scan done flag D mx mw mp input words full hFull
  have right:g.indices 178241=b.indices 178241:=quantized_gram_head_reads go _ (by decide)
  have left:g.indices 178111=b.indices 178111:=quantized_gram_head_reads go _ (by decide)
  have slot:g.indices 183040=b.indices 183040:=integers_keep_factor_cache go _ (by decide)
  have combined:=execute_sequence referenceBothGramProgram quantizeBothGrams _ _ _ _ _ full hFull go
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 183040 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 183040
  rw [right,left,slot]
  exact bounds
#print axioms measured_gram_dense_r_intervals
#print axioms integer_gram_dense_r_intervals
end NLARootBatch.MomentConstruction
end
