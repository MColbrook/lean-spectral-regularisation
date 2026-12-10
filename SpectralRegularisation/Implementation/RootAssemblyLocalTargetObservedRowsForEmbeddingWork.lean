module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEstimatePublishedWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedQueryInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllOriginalTargetsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEmbeddingSpansWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ExactHead NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLARootBatch.MomentEmbed NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy
 NLARootMixedQR NLALocalIterationMixedMomentExecutionData
open scoped Matrix.Norms.L2Operator
theorem observed_rows_for_embedding {p:Parameters}{r l k j τ M start atlas:ℕ}{A base:CMatrix p.n}{ref ready chosen origin a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(pc:a.pc=0)(dim:a.indices 180000=p.n)
    (nodes:a.indices 113707+2*p.n≤a.indices 31)(zn:∀i:Fin p.n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i)
    (ranks:max (a.indices 187430) (a.indices 187440)=M)(positive:1≤M):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let x:=fun i:Fin N=>sortedPoles D lv side (lowSortedIndex d i)
    let b:=lowSlotBase side
    let U:=rawMatrix a.memory (a.indices (b+1)) N k
    let C:=rawMatrix a.memory (a.indices (b+4)) k p.n
    let T:=τ+14
    let s:=taylorDepth τ p.n
    let m:=queryWidth T M s
    let wid:=(T+1)*N*(k*s)
    let stride:=wid+N+1
    let L:=subTail d (R side)
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) → LowStoredAt D lv side d z pick k origin a →
    QuerySource x T start (a.indices 31) a → a.indices 190379=s → a.indices (atlasBasePort side)=atlas →
    a.indices (atlasStridePort side)=stride → a.indices (if side then 192135 else 192132)=wid → atlas+2*stride^2≤a.indices 31 →
    a.indices (headPort side)+p.n≤a.indices 31 →
    (∀i:Fin p.n,a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side i) →
    (∀t:Fin p.n,∀i j:ActiveAtlasTerm N k s T,i.active x (orientedNodes side z t) → j.active x (orientedNodes side z t) →
      ‖i.entry a.memory atlas stride wid j-gramVectorPair (Lᴴ*L) (i.vector x U) (j.vector x U)‖≤128*(N:ℝ)^2*((2:ℝ)^(momentPrecision τ p.n))⁻¹) →
    ∃t f,execute (allOriginalTargets side) t a=some f ∧ Halted (allOriginalTargets side) f ∧ t≤2029*p.n*m^2 ∧
      TailSpans side p.n m f ∧ (∀i:Fin p.n,squaredNormEstimate (headAndTail side m i.val f) (actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side)) ∧
      f.indices 187500=m ∧ f.indices 187515=p.n ∧ a.indices 31≤f.indices 31 ∧ (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀j,sideAllocationKept side j → traversalIndex side j → f.indices j=a.indices j) ∧ ∀j,traversalReal j → f.registers j=a.registers j:=by
  intro lv d N x b U C T s m wid stride L qr low hier ord ap ds ct live heads hv atlasOk
  obtain ⟨source,nodesOk,rad,sep,apart⟩:=observed_query_inputs obs flag D z pick values near radB side low dim nodes zn
  obtain ⟨v,f,op,hf,fee,words,co,gr,width,size,floor,upper,kept,ix,re⟩:=
    all_original_targets a pc hier source ranks ord ap ds ct live nodesOk rad sep apart
  have pad:k≤M:=by
    rw [←ranks,←source.rank]
    cases side <;>simp [lowSlotBase]
  have cost:=manuscript_query_clock p.n N τ M k s (by have:=p.order;omega) (Nat.sub_le _ _) pad positive rfl
  have oldHead:f.indices (headPort side)=a.indices (headPort side):=ix _ (by cases side <;>decide +kernel) (by cases side <;>decide +kernel)
  have headSame:f.indices (leasedSlot side)=a.indices (leasedSlot side):=ix _ (by cases side <;>decide +kernel) (by cases side <;>decide +kernel)
  have bound:a.indices 31≤targetGBase (targetCBase (a.indices 31) m p.n) m p.n:=by unfold targetCBase targetGBase;omega
  have grow:a.indices 31≤f.indices 31:=bound.trans floor
  refine ⟨v,f,op,hf,fee.trans cost,embedding_spans side p.n m _ _ f co gr le_rfl floor (by rw [oldHead];exact heads.trans grow),
    ?_,width,size,grow,kept,ix,re⟩
  intro i
  obtain ⟨entry,axes,word⟩:=words i
  have small:a.indices (leasedSlot side)+i.val<a.indices 31:=by
    have port:leasedSlot side=headPort side:=by cases side <;>rfl
    rw [port];have:=i.isLt;omega
  have read:f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side i:=by
    rw [headSame,kept _ small];exact hv i
  have pt:(if side then star (z i) else z i)=orientedNodes side z i:=by cases side <;>rfl
  rw [pt] at word
  exact estimate_published_target obs flag D z pick X W values near radB side Q R i a entry f a.memory
      atlas (a.indices 31) (targetCBase (a.indices 31) m p.n) axes pad qr low read co gr word (atlasOk i)
end NLARootBatch.LocalTarget
end
