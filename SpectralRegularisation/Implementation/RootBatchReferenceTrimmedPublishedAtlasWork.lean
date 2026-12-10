module

public import SpectralRegularisation.Implementation.RootBatchReferenceExactPublishedAtlasBaseWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTrimAtlasWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishCurrentAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualSourceSceneWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasQueryFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasSourceFrameWork
public import SpectralRegularisation.Implementation.RootBatchMomentAtlasHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
set_option maxHeartbeats 6000000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootGeneralCandidate NLARootBatch.Gather NLAResolventTrueVectors NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators
def trimmedPublishedAtlas(side:Bool):=sequenceProgram (publishCurrentAtlas side) (program (trimAtlasWorkspace side))
theorem trimmed_published_atlas {n d p floor τ start k s r l live:ℕ}{origin:MachineState}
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
    ∃t f,execute (trimmedPublishedAtlas side) t a=some f ∧ Halted (trimmedPublishedAtlas side) f ∧
      t≤sourceAtlasPrice T n N k s (a.indices 31) p+4 ∧
      f.indices (atlasBasePort side)=pairScheduleEnd (productSlabEnd (a.indices 31+featureSlabSize T N (k*s)) N (k*s) (T+1)) T N ∧
      f.indices (atlasDimensionPort side)=dim ∧ f.indices (atlasSingletonPort side)=W ∧
      f.indices 31=f.indices (atlasBasePort side)+2*dim^2 ∧ a.indices 31≤f.indices (atlasBasePort side) ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ QuerySource x T start live f ∧
      LowStoredAt D lv side d z pick k origin f ∧
      (∀i∈activeSourcePorts,f.indices i=a.indices i) ∧ f.registers 106180=a.registers 106180 ∧
      ∀pt:ℂ,‖pt‖≤2 → ∀i j:ActiveAtlasTerm N k s T,i.active x pt → j.active x pt →
        ‖i.entry f.memory (f.indices (atlasBasePort side)) dim W j-gramVectorPair G (i.vector x U) (j.vector x U)‖≤128*(N:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro T N x U W dim G low geo windows depth narrow bits mesh shift radix bank np sep rad
  obtain ⟨t,g,run,hg,bill,B0,D0,W0,room,base,old,query,stored,ports,proxy,acc⟩:=
    publish_current_atlas_exact_base side D z pick lv R a pc low geo windows depth narrow bits mesh shift radix bank np sep rad
  let g0:MachineState:={g with pc:=0}
  let h:=NLANaturalIndexCode.run (trimAtlasWorkspace side) g0
  obtain ⟨offset,atOffset⟩ : ∃q:ℕ,q=(publishCurrentAtlas side).length:=⟨_,rfl⟩
  let out:=relocateState offset h
  obtain ⟨go,hf,last,mem,re,ix⟩:=trim_atlas_workspace side g0 rfl
  have B1:out.indices (atlasBasePort side)=g.indices (atlasBasePort side):=ix _ (by cases side <;>decide)
  have D1:out.indices (atlasDimensionPort side)=dim:=(ix _ (by cases side <;>decide)).trans D0
  have W1:out.indices (atlasSingletonPort side)=W:=(ix _ (by cases side <;>decide)).trans W0
  have exactFront:out.indices 31=out.indices (atlasBasePort side)+2*dim^2:=by
    change h.indices 31=_;rw [last];change g.indices (atlasBasePort side)+2*(g.indices (atlasDimensionPort side))^2=_;rw [D0,B1]
  have growth:a.indices 31≤out.indices 31:=by rw [exactFront,B1];exact base.trans (Nat.le_add_right _ _)
  have prefix':∀y,y<a.indices 31 → out.memory y=a.memory y:=fun y hy=>(congrFun mem y).trans (old y hy)
  have q:QuerySource x T start live out:=by
    apply QuerySource.move (f:=out) query (geo.present.trans growth) (fun i _=>congrFun mem i)
    intro i hi;have non31:∀v∈sourceGeometryPorts,v≠31:=by decide +kernel
    exact ix i (non31 i hi)
  have all(i:ℕ)(hi:i∈activeSourcePorts):out.indices i=a.indices i:=by
    have non31:∀v∈activeSourcePorts,v≠31:=by decide +kernel
    exact (ix i (non31 i hi)).trans (ports i hi)
  have kept:LowStoredAt D lv side d z pick k origin out:=LowStoredAt.transport (f:=out) low growth prefix' (by
    intro i hr;apply all;interval_cases i <;>cases side <;>decide)
  have seqRun:execute (trimmedPublishedAtlas side) (t+1+3) a=some out:=by
    dsimp only [out];rw [atOffset];exact execute_sequence (publishCurrentAtlas side) (program (trimAtlasWorkspace side)) a g h t 3 run hg go
  have seqHalt:Halted (trimmedPublishedAtlas side) out:=by
    dsimp only [out];rw [atOffset];exact halted_sequence (publishCurrentAtlas side) (program (trimAtlasWorkspace side)) h hf
  refine ⟨_,out,seqRun,seqHalt,Nat.add_le_add_right bill 4,B1.trans B0,D1,W1,exactFront,
    base.trans_eq B1.symm,prefix',q,kept,all,(congrFun re _).trans proxy,?_⟩
  intro pt radius i j hi hj
  change ‖i.entry h.memory (out.indices (atlasBasePort side)) dim W j-_‖≤_
  rw [mem,B1];exact acc pt radius i j hi hj
end NLARootBatch.MomentGeometry
end
