module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualSourceSceneWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasQueryFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasSourceFrameWork
public import SpectralRegularisation.Implementation.RootBatchMomentAtlasHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootGeneralCandidate NLARootBatch.Gather NLAResolventTrueVectors NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators
def publishCurrentAtlas (side:Bool):=sequenceProgram (originalCompleteMomentAtlas side) (program (publishAtlasHeader side))
def sourceAtlasPrice (T n k r s B p:ℕ):ℕ:=taylorSetupClock T n k r s B p+
  ((T+1)*((T+1)*(6561*k*ticketRowRate k B (r*s)+10*k)+k*(99*Nat.clog 2 (B+1)+252)+9)+1)+extraNearPrice T k (r*s)+25*k+12+1+4
theorem publish_current_atlas {n d p floor τ start k s r l live:ℕ}{origin:MachineState}
    (side:Bool)(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(lv:Fin n→ℕ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0):
    let T:=τ+14
    let N:=n-d
    let x:=fun i:Fin N=>sourcePole side D (sortedPermutation lv (lowSortedIndex d i))
    let U:=rawMatrix a.memory (a.indices (lowSlotBase side+1)) N k
    let W:=(T+1)*N*(k*s)
    let dim:=W+N+1
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    LowStoredAt D lv side d z pick k origin a → QuerySource x T start live a →
    StoredAtlasWindows p T floor (a.indices (gramDirectoryPort side)) (a.indices 31) x R a.memory →
    a.indices 190379=s → a.indices 187462=N → a.indices 187463=momentPackingBits n p →
    a.registers 187464=groupMesh (momentPackingBits n p) → a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ) →
    a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ) →
    IntegerGramBank n d p R (a.indices (mantissaPort side)) a → 1≤n →
    (∀i j:Fin N,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖) → (∀i,‖x i‖≤2) →
    ∃t f,execute (publishCurrentAtlas side) t a=some f ∧ Halted (publishCurrentAtlas side) f ∧
      t≤sourceAtlasPrice T n N k s (a.indices 31) p ∧
      f.indices (atlasDimensionPort side)=dim ∧ f.indices (atlasSingletonPort side)=W ∧
      f.indices (atlasBasePort side)+2*dim^2≤f.indices 31 ∧ a.indices 31≤f.indices (atlasBasePort side) ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ QuerySource x T start live f ∧
      LowStoredAt D lv side d z pick k origin f ∧
      (∀i∈activeSourcePorts,f.indices i=a.indices i) ∧ f.registers 106180=a.registers 106180 ∧
      ∀pt:ℂ,‖pt‖≤2 → ∀i j:ActiveAtlasTerm N k s T,i.active x pt → j.active x pt →
        ‖i.entry f.memory (f.indices (atlasBasePort side)) dim W j-gramVectorPair G (i.vector x U) (j.vector x U)‖≤128*(N:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro T N x U W dim G low geo windows depth narrow bits mesh shift radix bank np sep rad
  obtain ⟨scene,unit⟩:=scene_of_current_low_words D z pick lv side R low geo windows depth
  let ctrl:ProductCacheControls n d p start a:=⟨geo.dimension,geo.stride,geo.startAddr,geo.depth,geo.leaves,bits,mesh,shift,radix⟩
  obtain ⟨u,g,run,hg,cost,base,sz,near,room,old,accuracy⟩:=original_active_moment_atlas side x U R a pc scene ctrl bank narrow mesh (QuerySource.tickets geo) np sep rad unit
  let g0:MachineState:={g with pc:=0}
  obtain ⟨f,pub,hf,A0,D0,W0,mem,re,ix⟩:=publish_atlas_header side g0 rfl
  let out:=relocateState (originalCompleteMomentAtlas side).length f
  have ext(q:ℕ)(hi:q<a.indices 31):out.memory q=a.memory q:=(congrFun mem q).trans (old q hi)
  have B0:out.indices (atlasBasePort side)=g.indices 192100:=A0
  have gfront:out.indices 31=g.indices 31:=ix _ (by cases side <;>decide)
  have fit:out.indices (atlasBasePort side)+2*dim^2≤out.indices 31:=by rw [B0,base,gfront];exact room
  have grow:a.indices 31≤out.indices (atlasBasePort side):=by
    rw [B0,base];unfold pairScheduleEnd productSlabEnd
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have big:a.indices 31≤out.indices 31:=grow.trans ((Nat.le_add_right _ _).trans fit)
  have query:QuerySource x T start live out:=geo.move (geo.present.trans big) (fun y hi=>ext y (hi.trans_le geo.present)) (by
    intro j q;have safe:∀i∈sourceGeometryPorts,i∉[192139,atlasBasePort side,atlasDimensionPort side,atlasSingletonPort side]:=by cases side <;>decide +kernel
    exact (ix j (safe j q)).trans ((complete_atlas_keeps_query side run).1 j q))
  have saved:∀i∈activeSourcePorts,out.indices i=a.indices i:=by
    have safe:∀i∈activeSourcePorts,i∉[192139,atlasBasePort side,atlasDimensionPort side,atlasSingletonPort side]:=by cases side <;>decide +kernel
    exact fun j q=>(ix j (safe j q)).trans ((complete_atlas_keeps_sources side run).1 j q)
  have family:LowStoredAt D lv side d z pick k origin out:=low.transport big ext (by
    intro j le;apply saved;interval_cases j <;>cases side <;>decide)
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ run hg pub,halted_sequence _ _ _ hf,?_,D0.trans sz,W0.trans near,fit,grow,ext,
    query,family,saved,(congrFun re _).trans (complete_atlas_keeps_sources side run).2,?_⟩
  · change u+1+4≤sourceAtlasPrice T n N k s (a.indices 31) p
    exact Nat.add_le_add_right (Nat.add_le_add_right cost 1) 4
  · intro pt pr i j li lj;change ‖i.entry f.memory _ _ _ j-_‖≤_
    change ‖i.entry f.memory (out.indices (atlasBasePort side)) dim W j-_‖≤_
    rw [mem,B0,base];exact accuracy pt pr i j li lj
end NLARootBatch.MomentGeometry
end
